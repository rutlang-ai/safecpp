#!/usr/bin/env python3
"""Verify Lean 4 bv_decide arithmetic proofs, CStringSafety lattice proofs, and C++ differential oracle."""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "proofs" / "lean"

ORACLE_BINARY: Path | None = None
LAKE_BINARY: Path | None = None

REQUIRED_ARITHMETIC_THEOREMS = (
    "uaddOverflow_iff_lt",
    "usubOverflow_iff_lt",
    "modular_shift_left_eq_mul",
    "tryAddU64_exact",
    "trySubU64_exact",
    "sadd_no_overflow_exact",
    "ssub_no_overflow_exact",
    "u64_le_nonneg_max_implies_nonneg_i64",
    "tryU64ToI64_exact",
    "trySignedMagnitude_exact",
    "trySignedMagnitude_rejects_unrepresentable",
    "fitsBytesSigned64_sound",
    "fitsBytesSigned32_no_truncation",
    "cursorTryLimit_preserves_inv",
    "cursorTrySkip_preserves_inv",
    "cursorTrySubReader_sound_and_disjoint",
    "readBe16_exact",
    "readBe32_exact",
    "readBe64_exact",
    "writerInit_inv",
    "writer_append_guard_no_wrap",
    "writerTryPush_preserves_inv",
    "writerTryAppend_preserves_inv",
    "tryFromBufferExact_no_wrap",
)

REQUIRED_LATTICE_THEOREMS = (
    "absLe_refl",
    "absLe_trans",
    "absJoin_upper_left",
    "absJoin_upper_right",
    "absJoin_least",
    "absJoin_comm_le",
    "absJoin_assoc_le",
    "absJoin_idem_le",
    "sound_mono",
    "sound_join_left",
    "sound_join_right",
    "transferWriteInterior_sound",
    "transferWriteArray_sound",
    "transferWriteViaPtr_sound",
    "transferWriteViaSlot_sound",
    "transferAssignPtr_sound",
    "transferSelfPtrArith_sound",
    "transferAssignViaSlotWeak_sound",
    "transferEscapeSlot_sound",
    "stale_snapshot_ref_unsound",
    "missing_ptr_nul_invalidation_unsound",
)

PURE_CORE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BV_DECIDE_ALLOWED_EXTRA = {"Lean.ofReduceBool", "Lean.trustCompiler"}
BV_DECIDE_CERT_RE = re.compile(r"^SafeCpp\.ArithmeticBounds\.[A-Za-z0-9_]+\._native\.bv_decide\.ax_[0-9_]+$")


def find_lake() -> Path | None:
    if LAKE_BINARY and LAKE_BINARY.is_file():
        return LAKE_BINARY
    if env := os.environ.get("SAFECPP_LAKE"):
        p = Path(env)
        if p.is_file():
            return p
    if which := shutil.which("lake"):
        return Path(which)
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return elan_lake
    return None


def find_oracle_binary() -> Path | None:
    if ORACLE_BINARY and ORACLE_BINARY.is_file():
        return ORACLE_BINARY
    if env := os.environ.get("SAFECPP_ARITHMETIC_ORACLE_BIN"):
        p = Path(env)
        if p.is_file():
            return p
    return None


class LeanBvAndLatticeTests(unittest.TestCase):
    def test_proof_structure_and_no_sorry(self) -> None:
        arith_file = LEAN_DIR / "ArithmeticBounds.lean"
        lattice_file = LEAN_DIR / "CStringLattice.lean"
        diff_file = LEAN_DIR / "ArithmeticDiffCheck.lean"
        lakefile = LEAN_DIR / "lakefile.toml"
        toolchain = LEAN_DIR / "lean-toolchain"

        for required in (arith_file, lattice_file, diff_file, lakefile, toolchain):
            self.assertTrue(required.is_file(), f"Missing Lean file: {required}")

        arith_src = arith_file.read_text(encoding="utf-8")
        lattice_src = lattice_file.read_text(encoding="utf-8")
        diff_src = diff_file.read_text(encoding="utf-8")

        for thm in REQUIRED_ARITHMETIC_THEOREMS:
            self.assertRegex(
                arith_src,
                rf"(?m)^theorem\s+{re.escape(thm)}\b",
                f"Missing required ArithmeticBounds theorem: {thm}",
            )

        for thm in REQUIRED_LATTICE_THEOREMS:
            self.assertRegex(
                lattice_src,
                rf"(?m)^theorem\s+{re.escape(thm)}\b",
                f"Missing required CStringLattice theorem: {thm}",
            )

        for name, src in (
            ("ArithmeticBounds.lean", arith_src),
            ("CStringLattice.lean", lattice_src),
            ("ArithmeticDiffCheck.lean", diff_src),
        ):
            self.assertNotRegex(src, r"\bsorry\b", f"{name} must not contain 'sorry'")
            self.assertNotRegex(src, r"(?m)^\s*axiom\b", f"{name} must not declare custom axioms")

    def test_lean_bv_decide_lattice_axioms_and_cpp_diff(self) -> None:
        lake = find_lake()
        if not lake:
            if os.environ.get("SAFECPP_REQUIRE_LEAN") == "1":
                self.fail("SAFECPP_REQUIRE_LEAN=1 but 'lake' was not found")
            self.skipTest("Lean 4 / lake not available")

        env = os.environ.copy()
        env["PATH"] = f"{lake.parent}:{env.get('PATH', '')}"

        with tempfile.TemporaryDirectory(prefix="safecpp-bv-lean-") as tmp:
            work_lean = Path(tmp) / "lean"
            work_lean.mkdir()
            for src in LEAN_DIR.iterdir():
                if src.is_file() and (
                    src.suffix == ".lean" or src.name in ("lean-toolchain", "lakefile.toml")
                ):
                    shutil.copy2(src, work_lean / src.name)

            build = subprocess.run(
                [str(lake), "build", "ArithmeticBounds", "CStringLattice", "arithmetic_diff_check"],
                cwd=work_lean,
                env=env,
                capture_output=True,
                text=True,
                timeout=240,
            )
            self.assertEqual(
                build.returncode,
                0,
                f"lake build failed:\nSTDOUT:\n{build.stdout}\nSTDERR:\n{build.stderr}",
            )

            # 1. Verify CStringLattice theorems depend ONLY on pure core Lean axioms (zero bv_decide / sorry).
            lattice_ax_src = "\n".join(
                ["import CStringLattice"]
                + [f"#print axioms SafeCpp.CStringLattice.{t}" for t in REQUIRED_LATTICE_THEOREMS]
            ) + "\n"
            lattice_ax = subprocess.run(
                [str(lake), "env", "lean", "--stdin"],
                cwd=work_lean,
                env=env,
                input=lattice_ax_src,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(
                lattice_ax.returncode,
                0,
                f"#print axioms (CStringLattice) failed:\n{lattice_ax.stdout}\n{lattice_ax.stderr}",
            )
            self.assertNotIn("sorryAx", lattice_ax.stdout + lattice_ax.stderr)
            for match in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", lattice_ax.stdout):
                axioms = {tok.strip() for tok in match.group(1).split(",") if tok.strip()}
                unexpected = axioms - PURE_CORE_AXIOMS
                self.assertFalse(
                    unexpected,
                    f"Unexpected axioms in CStringLattice: {unexpected}",
                )

            # 2. Verify ArithmeticBounds theorems depend ONLY on core axioms + Lean's bv_decide LRAT certs.
            arith_ax_src = "\n".join(
                ["import ArithmeticBounds"]
                + [f"#print axioms SafeCpp.ArithmeticBounds.{t}" for t in REQUIRED_ARITHMETIC_THEOREMS]
            ) + "\n"
            arith_ax = subprocess.run(
                [str(lake), "env", "lean", "--stdin"],
                cwd=work_lean,
                env=env,
                input=arith_ax_src,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(
                arith_ax.returncode,
                0,
                f"#print axioms (ArithmeticBounds) failed:\n{arith_ax.stdout}\n{arith_ax.stderr}",
            )
            self.assertNotIn("sorryAx", arith_ax.stdout + arith_ax.stderr)
            for match in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", arith_ax.stdout):
                axioms = {tok.strip() for tok in match.group(1).split(",") if tok.strip()}
                unexpected = {
                    ax
                    for ax in axioms
                    if ax not in PURE_CORE_AXIOMS
                    and ax not in BV_DECIDE_ALLOWED_EXTRA
                    and not BV_DECIDE_CERT_RE.match(ax)
                }
                self.assertFalse(
                    unexpected,
                    f"Unexpected axioms in ArithmeticBounds: {unexpected}",
                )

            # 3. Differential check: Lean BitVec executable model vs real C++23 safecpp headers.
            lean_diff_exe = work_lean / ".lake" / "build" / "bin" / "arithmetic_diff_check"
            self.assertTrue(lean_diff_exe.is_file(), f"Missing {lean_diff_exe}")

            # Verify both 64-bit and 32-bit size_t modes emit consistent vectors cleanly.
            lean_outputs: dict[str, list[str]] = {}
            for bits in ("64", "32"):
                out = subprocess.run(
                    [str(lean_diff_exe), "--size-t-bits", bits],
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=True,
                ).stdout.splitlines()
                self.assertGreater(
                    len(out),
                    200,
                    f"Unexpectedly few differential test vectors from Lean ({bits}-bit)",
                )
                self.assertEqual(
                    out[0],
                    f"size_t_bits\t{bits}",
                    f"Unexpected size_t_bits header for {bits}-bit Lean output: {out[0]!r}",
                )
                lean_outputs[bits] = out

            self.assertIn(
                "fits_bytes_i64\t4294967296\t9223372036854775807\ttrue",
                lean_outputs["64"],
            )
            self.assertFalse(
                any(line.startswith("fits_bytes_i32\t") for line in lean_outputs["64"]),
                "64-bit Lean output must not emit fits_bytes_i32 lines",
            )
            self.assertIn(
                "fits_bytes_i32\t4294967296\t4294967295\tfalse",
                lean_outputs["32"],
            )
            self.assertFalse(
                any(line.startswith("fits_bytes_i64\t") for line in lean_outputs["32"]),
                "32-bit Lean output must not emit fits_bytes_i64 lines",
            )

            oracle_bin = find_oracle_binary()
            if oracle_bin:
                cpp_out = subprocess.run(
                    [str(oracle_bin)],
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=True,
                ).stdout.splitlines()
                self.assertGreater(len(cpp_out), 0, "Empty output from C++ differential oracle")
                m = re.fullmatch(r"size_t_bits\t(32|64)", cpp_out[0])
                self.assertIsNotNone(
                    m,
                    f"Unexpected size_t_bits header from C++ oracle: {cpp_out[0]!r}",
                )
                assert m is not None
                size_t_bits = m.group(1)
                lean_out = subprocess.run(
                    [str(lean_diff_exe), "--size-t-bits", size_t_bits],
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=True,
                ).stdout.splitlines()
                self.assertEqual(
                    len(lean_out),
                    len(cpp_out),
                    f"Differential vector count mismatch ({size_t_bits}-bit): Lean={len(lean_out)} vs C++={len(cpp_out)}",
                )
                for idx, (l_line, c_line) in enumerate(zip(lean_out, cpp_out), start=1):
                    self.assertEqual(
                        l_line,
                        c_line,
                        f"Lean vs C++ mismatch ({size_t_bits}-bit) at vector line {idx}:\n  Lean: {l_line}\n  C++:  {c_line}",
                    )
            elif os.environ.get("SAFECPP_REQUIRE_LEAN") == "1":
                self.fail(
                    "SAFECPP_REQUIRE_LEAN=1 but test_safecpp_arithmetic_diff_oracle binary was not provided"
                )


if __name__ == "__main__":
    argv = [sys.argv[0]]
    i = 1
    while i < len(sys.argv):
        if sys.argv[i] == "--oracle-binary" and i + 1 < len(sys.argv):
            ORACLE_BINARY = Path(sys.argv[i + 1])
            i += 2
        elif sys.argv[i] == "--lake" and i + 1 < len(sys.argv):
            LAKE_BINARY = Path(sys.argv[i + 1])
            i += 2
        else:
            argv.append(sys.argv[i])
            i += 1
    sys.argv = argv
    unittest.main()
