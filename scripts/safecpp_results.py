"""Per-command results, local success cache and SARIF output for safecpp."""

from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import quote


def write_atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    stream = tempfile.NamedTemporaryFile(dir=path.parent, delete=False)
    temporary = Path(stream.name)
    try:
        with stream:
            stream.write(data)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def file_digest(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


class SuccessCache:
    """Only reuse a fully checked command with no gate findings or compiler errors."""

    def __init__(self, directory, compiler, plugin):
        self.directory = directory
        binary = shutil.which(compiler)
        if not binary:
            raise ValueError(f'compiler not found: {compiler}')
        files = (binary, plugin, __file__, Path(__file__).with_name('safecpp_cli.py'))
        self.tools = [file_digest(path) for path in files]
        self.env = sorted(os.environ.items())

    def lookup(self, cwd, source, command, flags):
        # Re-resolve includes on every run, including newly shadowed headers.
        # Opaque compiler inputs cannot be fingerprinted by rewriting includes.
        if any(f.startswith(('@', '-include-pch', '-fmodule', '-ivfsoverlay', '-Xclang',
                             '-fplugin', '-Wp,', '-M', '-P', '-o')) for f in flags):
            return None, None
        scan = subprocess.run([command[0], *flags, '-E', '-frewrite-includes'],
                              cwd=cwd, capture_output=True)
        if (scan.returncode or not scan.stdout or
                re.search(rb'__(TIME|DATE|TIMESTAMP)__', scan.stdout)):
            return None, None
        # Treat any embed token as opaque; conservative false cache misses are
        # preferable to missing bytes hidden by comments, digraphs, or embeds.
        if re.search(rb'\b(?:embed|__has_embed|__pp_embed)\b', scan.stdout):
            return None, None
        identity = json.dumps([str(cwd), str(source), list(map(str, command)),
                               self.tools, self.env]).encode()
        key = hashlib.sha256(identity).hexdigest()
        path = self.directory / key
        digest = hashlib.sha256(scan.stdout).hexdigest()
        try:
            record = json.loads(path.read_bytes())
            if (isinstance(record, list) and len(record) == 2 and record[0] == digest and
                    isinstance(record[1], list) and all(isinstance(line, str) for line in record[1])):
                return None, record[1]
        except (FileNotFoundError, ValueError):
            pass
        return (path, digest), None

    @staticmethod
    def save(receipt, lines):
        path, digest = receipt
        write_atomic(path, json.dumps([digest, lines]).encode())


@dataclass
class Result:
    cwd: Path
    source: Path
    lines: list
    counts: dict
    returncode: int = 0
    cached: bool = False

    @property
    def failed(self):
        return bool(self.returncode or any(self.counts.values()))


DIAGNOSTIC = re.compile(r'^(.+?):(\d+):(\d+): (warning|(?:fatal )?error): (.+)$')
PTR_ARITH_MESSAGES = frozenset((
    'raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int',
    'raw pointer increment or decrement risks out-of-bounds memory access',
    'subscripting raw pointer without bounds; use bounded span or range_int',
    'constant array index out of bounds',
))
ARRAY_BOUNDS_DIAGNOSTIC = re.compile(r'\[[^\]]*(?:-Werror=|-W)array-bounds\b')
LIFETIME_EXT_MESSAGES = frozenset((
    'persistent struct field stores raw pointer, reference, or non-owning view',
    'use of iterator, pointer, or view invalidated by container mutation',
    'escaping lambda captures local variable or this by reference',
    'coroutine parameter passed by reference or non-owning view may dangle across suspension',
    'use of object after std::move',
))
DANGLING_DIAGNOSTIC = re.compile(r'\[[^\]]*(?:-Werror=|-W)dangling(?:-[a-z0-9-]+)?\b')
EXTRA_MESSAGES = frozenset((
    'const_cast removes cv-qualification and risks undefined behavior',
    'object slicing drops derived subobject when copying or assigning by value',
    'deleting polymorphic object through class without virtual destructor',
    'unbounded string specifier in scanf-family function',
    'call to weak PRNG; use a cryptographically secure RNG',
    'C-style variadic function bypasses type safety; use variadic templates',
    'memcpy with identical source and destination; use memmove',
    'memset called with zero length (arguments may be transposed)',
    'unchecked dereference of optional/expected value',
    'SAFECPP_OUT_PARAM parameter may be left uninitialized on return',
    'raw byte operation on struct with padding bytes may leak uninitialized memory',
))
FORMAT_DIAGNOSTIC = re.compile(r'\[[^\]]*(?:-Werror=|-W)format(?:-security|-nonliteral)?\b')

NUMERIC_GATES = {
    'u64-to-i64': (
        'explicit non-i64 to i64 conversion requires a range proof',
        'use a value conversion for integer or enum bit casts',
        'u64 to i64 conversion requires a range proof',
    ),
    'overflow-result': (
        'checked arithmetic status requires [[nodiscard]]',
        'checked arithmetic requires an explicit return from a nodiscard function',
    ),
    'integer-arithmetic': (
        'integer arithmetic needs a range proof',
        'use range_int::index() or at() for array indexing',
        'narrow a range_int with a range-checked conversion',
        'integer arithmetic result may not fit the destination',
    ),
    'nodiscard': (
        'void cast discards a [[nodiscard]] result',
        'use a pointer for a mutable scalar parameter',
        'non-void functions require [[nodiscard]]',
    ),
    'address-addition': (
        'use bounded offsets for address arithmetic or validate a raw span explicitly',
    ),
    'cast-style': (
        'narrowing numeric functional casts are prohibited',
        'widening runtime integer functional casts are prohibited',
        'integer static_cast is prohibited',
        'static_cast is prohibited',
        'C-style casts are prohibited',
    ),
    'str-bound': (
        'Str length bounds must use signed or checked range integers',
        'Str length narrowing requires checked conversion',
    ),
    'numeric-accumulator': (
        'Narrow radix accumulator requires checked range storage',
    ),
    'signed-buffer': (
        'narrow buffer extent in strict signed function',
        'use i64 or range_int for buffer size and offset arithmetic',
    ),
    'u32-parameters': (
        '32-bit integer field requires a named ABI or protocol type',
        'type source introduces an unmarked 32-bit unsigned parameter',
        'type source introduces an unmarked 32-bit integer field',
    ),
    'mixed-sign-compare': (
        'mixed signed and unsigned integer comparison; align operand types or widen via range_int',
    ),
}
NUMERIC_MESSAGE_GATE = {
    message: gate
    for gate, messages in NUMERIC_GATES.items()
    for message in messages
}
NUMERIC_MESSAGE_PREFIXES = (
    ('32-bit unsigned parameter requires a named ABI or protocol type', 'u32-parameters'),
)
RESOURCE_MESSAGES = frozenset((
    'resource handle leaked without release',
    'overwriting open resource handle leaks previous resource',
    'double release/close of resource handle',
    'resource handle released with mismatched releaser',
    'use of resource handle after close/release',
))


def findings(result):
    # Share the exact messages used by the repository inventory. Never treat
    # unrelated compiler warnings as lifetime findings.
    from check_ast_gates import UAF_MESSAGE_GATE

    seen = Counter()
    error = False
    for line in result.lines:
        match = DIAGNOSTIC.match(line)
        if not match:
            continue
        filename, row, column, severity, message = match.groups()
        gate = UAF_MESSAGE_GATE.get(message) or NUMERIC_MESSAGE_GATE.get(message)
        if not gate:
            for prefix, prefix_gate in NUMERIC_MESSAGE_PREFIXES:
                if message.startswith(prefix):
                    gate = prefix_gate
                    break
        if message in PTR_ARITH_MESSAGES:
            gate = 'ptr-arith'
        elif message in RESOURCE_MESSAGES:
            gate = 'resource'
        elif message.startswith(("read before definite initialization of '",
                                 "constructor may leave field '",
                                 "incomplete definite initialization analysis")):
            gate = 'init'
        elif message.startswith('[reset] '):
            gate = 'reset'
        elif message.startswith('[lifetime] '):
            gate = 'lifetime'
        elif message.startswith('[shard] '):
            gate = 'shard'
        elif message.startswith('[sensitive] '):
            gate = 'sensitive'
        elif message.startswith('[cstring] '):
            gate = 'cstring'
        elif message.startswith('[null] '):
            gate = 'null'
        elif message.startswith('[crypto] '):
            gate = 'crypto'
        elif message.startswith('[stack] '):
            gate = 'stack'
        elif message.startswith('[type] '):
            gate = 'type'
        elif message in LIFETIME_EXT_MESSAGES:
            gate = 'lifetime-ext'
        elif message in EXTRA_MESSAGES:
            gate = 'extra'
        if gate:
            seen[gate] += 1
        elif severity == 'warning':
            continue
        if severity != 'warning':
            error = True
        if not gate and message.startswith(('borrowed view escapes', 'asynchronous operation retains',
                                            'asynchronous retention must', 'a parameter cannot be both')):
            gate = 'borrow'
        if not gate and message.startswith(('returned view borrows', 'resource contract',
                                            'view source must', 'view requires', 'incomplete UAF CFG',
                                            'SAFECPP_NO_REENTER')):
            gate = 'cfg'
        if not gate and ARRAY_BOUNDS_DIAGNOSTIC.search(message):
            gate = 'ptr-arith'
        if not gate and DANGLING_DIAGNOSTIC.search(message):
            gate = 'lifetime-ext'
        if not gate and (FORMAT_DIAGNOSTIC.search(message) or
                         message.startswith('format string is not a string literal')):
            gate = 'extra'
        yield gate or 'clang', message, (result.cwd / filename).resolve(), int(row), int(column)
    for gate, count in result.counts.items():
        missing = count - seen[gate]
        if missing > 0:
            yield gate, f'{missing} {gate} findings without diagnostic locations', result.source, None, None
    if result.returncode and not error:
        yield 'clang', f'Clang failed ({result.returncode})', result.source, None, None


def write_sarif(path, results, root, failure=None):
    rules = {}
    entries = []
    emitted = set()
    for result in results:
        if not result.failed:
            continue
        for finding in findings(result):
            if finding in emitted:
                continue
            emitted.add(finding)
            gate, message, filename, line, column = finding
            rule = f'safecpp/{gate}'
            rules[rule] = {'id': rule}
            uri = (quote(filename.relative_to(root).as_posix()) if root in filename.parents
                   else filename.as_uri())
            location = {'artifactLocation': {'uri': uri}}
            if line:
                location['region'] = {'startLine': line, 'startColumn': max(1, column)}
            entries.append({'ruleId': rule, 'level': 'error', 'message': {'text': message},
                            'locations': [{'physicalLocation': location}]})
    driver = {'name': 'safecpp', 'rules': list(rules.values())}
    invocation = {'executionSuccessful': not failure and not any(r.returncode for r in results)}
    if failure:
        invocation['toolExecutionNotifications'] = [{'level': 'error', 'message': {'text': failure}}]
    run = {'tool': {'driver': driver}, 'results': entries, 'invocations': [invocation]}
    report = {'version': '2.1.0', 'runs': [run]}
    write_atomic(path, (json.dumps(report, indent=2) + '\n').encode())
