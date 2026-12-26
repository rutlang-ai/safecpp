#!/usr/bin/env python3
"""Focused tests for dispatch_codex.py bounded-argument event spooling."""

import hashlib
import importlib.util
import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest import mock


SCRIPT_PATH = Path(__file__).with_name("dispatch_codex.py")
SPEC = importlib.util.spec_from_file_location("dispatch_codex", SCRIPT_PATH)
assert SPEC is not None and SPEC.loader is not None
dispatch_codex = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(dispatch_codex)


def make_stub_codex(bin_dir: Path, capture_file: Path, exit_code: int = 0) -> Path:
    stub = bin_dir / "codex"
    stub.write_text(
        f"#!/usr/bin/env python3\n"
        f"import json, sys\n"
        f"from pathlib import Path\n"
        f"Path({str(capture_file)!r}).write_text(json.dumps(sys.argv[1:]))\n"
        f"sys.exit({exit_code})\n",
        encoding="utf-8",
    )
    stub.chmod(0o755)
    return stub


def parse_summary(message: str) -> dict:
    marker = "Event summary:\n"
    _, _, summary_text = message.partition(marker)
    return json.loads(summary_text)


class DispatchCodexTest(unittest.TestCase):
    def run_cli(
        self, event: object, event_dir: Path, bin_dir: Path, cwd: Path | None = None
    ) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ)
        env["PATH"] = f"{bin_dir}{os.pathsep}{env.get('PATH', '')}"
        return subprocess.run(
            [
                sys.executable,
                str(SCRIPT_PATH),
                "--thread",
                "coord-thread-1",
                "--event-dir",
                str(event_dir),
            ],
            input=json.dumps(event, ensure_ascii=False),
            text=True,
            capture_output=True,
            check=False,
            env=env,
            cwd=cwd,
        )

    def test_large_event_uses_bounded_message_and_preserves_full_payload(self) -> None:
        large_body = ("review finding with unicode ✓ 中文 " * 3000)
        event = {
            "event": "review_completion_audit",
            "pr": "rutlang-ai/safecpp#11",
            "head_sha": "2f3ae8c8559d39f05cedbaf6f9a70614d0c49620",
            "summary_comment_id": "IC_summary_1",
            "summary_updated_at": "2026-12-26T06:00:00Z",
            "data": {
                "state": "OPEN",
                "head_sha": "2f3ae8c8559d39f05cedbaf6f9a70614d0c49620",
                "merge_state_status": "CLEAN",
                "title": "T" * 10000,
                "unresolved_threads": [{"id": "t1", "body": large_body}],
                "reviews": [{"id": "r1", "body": large_body}],
                "comments": [{"id": "c1", "body": large_body}],
                "failed_checks": [],
                "pending_checks": [{"name": "ci"}],
            },
        }
        raw_size = len(json.dumps(event, ensure_ascii=False, sort_keys=True).encode("utf-8"))
        self.assertGreater(raw_size, 256 * 1024)

        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            bin_dir = root / "bin"
            bin_dir.mkdir()
            event_dir = root / "events"
            capture_file = root / "argv.json"
            make_stub_codex(bin_dir, capture_file)

            result = self.run_cli(event, event_dir, bin_dir, cwd=root)
            self.assertEqual(result.returncode, 0, msg=result.stderr)

            argv = json.loads(capture_file.read_text(encoding="utf-8"))
            self.assertEqual(argv[:4], ["queue", "--thread", "coord-thread-1", "--message"])
            message = argv[4]
            self.assertLess(len(message.encode("utf-8")), 4096)
            self.assertNotIn(large_body[:200], message)

            summary = parse_summary(message)
            self.assertEqual(summary["event"], "review_completion_audit")
            self.assertEqual(summary["pr"], "rutlang-ai/safecpp#11")
            self.assertEqual(summary["head_sha"], "2f3ae8c8559d39f05cedbaf6f9a70614d0c49620")
            self.assertEqual(summary["state"], "OPEN")
            self.assertEqual(summary["merge_state_status"], "CLEAN")
            self.assertEqual(summary["summary_comment_id"], "IC_summary_1")
            self.assertEqual(summary["summary_updated_at"], "2026-12-26T06:00:00Z")
            self.assertEqual(
                summary["counts"],
                {
                    "unresolved_threads": 1,
                    "reviews": 1,
                    "comments": 1,
                    "failed_checks": 0,
                    "pending_checks": 1,
                },
            )

            event_path = Path(summary["event_path"])
            self.assertEqual(event_path.parent, event_dir.resolve())
            self.assertEqual(stat.S_IMODE(event_dir.stat().st_mode), 0o700)
            self.assertEqual(stat.S_IMODE(event_path.stat().st_mode), 0o600)
            stored_bytes = event_path.read_bytes()
            self.assertEqual(len(stored_bytes), summary["payload_bytes"])
            self.assertEqual(hashlib.sha256(stored_bytes).hexdigest(), summary["event_sha256"])
            self.assertEqual(json.loads(stored_bytes.decode("utf-8")), event)

    def test_distinct_events_do_not_clobber_and_retries_reuse_file(self) -> None:
        event_a = {"event": "changed", "pr": "owner/repo#1", "data": {"state": "OPEN", "seq": 1}}
        event_b = {"event": "changed", "pr": "owner/repo#1", "data": {"state": "OPEN", "seq": 2}}
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            bin_dir = root / "bin"
            bin_dir.mkdir()
            event_dir = root / "events"
            capture_file = root / "argv.json"
            make_stub_codex(bin_dir, capture_file)

            self.assertEqual(self.run_cli(event_a, event_dir, bin_dir, cwd=root).returncode, 0)
            summary_a1 = parse_summary(json.loads(capture_file.read_text())[4])

            self.assertEqual(self.run_cli(event_a, event_dir, bin_dir, cwd=root).returncode, 0)
            summary_a2 = parse_summary(json.loads(capture_file.read_text())[4])

            self.assertEqual(self.run_cli(event_b, event_dir, bin_dir, cwd=root).returncode, 0)
            summary_b = parse_summary(json.loads(capture_file.read_text())[4])

            self.assertEqual(summary_a1["event_path"], summary_a2["event_path"])
            self.assertNotEqual(summary_a1["event_path"], summary_b["event_path"])
            self.assertEqual(json.loads(Path(summary_a1["event_path"]).read_text()), event_a)
            self.assertEqual(json.loads(Path(summary_b["event_path"]).read_text()), event_b)
            self.assertEqual(len(list(event_dir.iterdir())), 2)

    def test_truncates_oversized_metadata_and_omits_non_scalar_fields(self) -> None:
        event = {
            "event": "E" * 5000,
            "pr": {"nested": "x" * 5000},
            "head_sha": "h" * 5000,
            "data": {"state": "S" * 5000, "merge_state_status": ["not-a-scalar"]},
        }
        with tempfile.TemporaryDirectory() as temporary:
            event_dir = Path(temporary) / "events"
            message = dispatch_codex.build_message(event, event_dir)
            self.assertLess(len(message.encode("utf-8")), 4096)
            summary = parse_summary(message)
            self.assertEqual(len(summary["event"]), dispatch_codex.MAX_SUMMARY_FIELD_CHARS + 3)
            self.assertNotIn("pr", summary)
            self.assertEqual(len(summary["head_sha"]), dispatch_codex.MAX_SUMMARY_FIELD_CHARS + 3)
            self.assertEqual(len(summary["state"]), dispatch_codex.MAX_SUMMARY_FIELD_CHARS + 3)
            self.assertNotIn("merge_state_status", summary)
            self.assertEqual(json.loads(Path(summary["event_path"]).read_text()), event)

    def test_write_failure_cleans_up_temp_file_and_returns_nonzero(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            event_dir = Path(temporary) / "events"
            with (
                mock.patch.object(dispatch_codex.os, "replace", side_effect=OSError("disk full")),
                mock.patch.object(
                    sys,
                    "argv",
                    ["dispatch_codex.py", "--thread", "t1", "--event-dir", str(event_dir)],
                ),
                mock.patch.object(sys, "stdin", io.StringIO('{"event": "changed"}')),
                redirect_stderr(io.StringIO()) as stderr,
            ):
                self.assertEqual(dispatch_codex.main(), 1)
            self.assertIn("disk full", stderr.getvalue())
            self.assertEqual(list(event_dir.iterdir()), [])

    def test_propagates_codex_exit_code_and_rejects_bad_stdin(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            bin_dir = root / "bin"
            bin_dir.mkdir()
            event_dir = root / "events"
            capture_file = root / "argv.json"
            make_stub_codex(bin_dir, capture_file, exit_code=17)

            result = self.run_cli({"event": "changed"}, event_dir, bin_dir, cwd=root)
            self.assertEqual(result.returncode, 17)

            env = dict(os.environ)
            env["PATH"] = f"{bin_dir}{os.pathsep}{env.get('PATH', '')}"
            for bad_input in ("", "   \n", "{not-json"):
                bad = subprocess.run(
                    [
                        sys.executable,
                        str(SCRIPT_PATH),
                        "--thread",
                        "coord-thread-1",
                        "--event-dir",
                        str(event_dir),
                    ],
                    input=bad_input,
                    text=True,
                    capture_output=True,
                    check=False,
                    env=env,
                    cwd=root,
                )
                self.assertEqual(bad.returncode, 2)

    def test_rejects_event_dir_inside_registered_worktree(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            worktree = Path(temporary) / "checkout"
            worktree.mkdir()
            fake_result = subprocess.CompletedProcess(
                ["git", "worktree", "list", "--porcelain"], 0, f"worktree {worktree}\n", ""
            )
            with mock.patch.object(dispatch_codex.subprocess, "run", return_value=fake_result):
                with self.assertRaisesRegex(ValueError, "outside git worktrees"):
                    dispatch_codex.validate_event_dir(worktree / "events")


if __name__ == "__main__":
    unittest.main()
