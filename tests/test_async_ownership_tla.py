#!/usr/bin/env python3
"""Verify the AsyncOwnership TLA+ specification (symbols + TLC positive/negative proofs)."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tla"))

from tlc_runner import TlcCase, check_tla_spec_symbols, run_tlc_case  # noqa: E402


def find_tla2tools_jar() -> Path | None:
    candidates = []
    if env := os.environ.get("TLA2TOOLS_JAR"):
        candidates.append(Path(env))
    candidates.extend([
        ROOT / ".builds" / "tla2tools.jar",
        ROOT.parent / ".builds" / "tla2tools.jar",
    ])
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    return None


class AsyncOwnershipTlaTests(unittest.TestCase):
    def test_spec_defines_required_operators(self) -> None:
        spec = ROOT / "tla" / "AsyncOwnership.tla"
        check_tla_spec_symbols(spec, ("Init", "Next", "Safety", "Spec", "Settles"))

    def test_tlc_positive_and_injected_fault_proofs(self) -> None:
        jar = find_tla2tools_jar()
        if not jar or not shutil.which("java"):
            self.skipTest("java or tla2tools.jar not available")

        spec_dir = ROOT / "tla"
        cases = [
            TlcCase(
                name="async_ownership_safe",
                module="AsyncOwnership",
                constants=(
                    "MaxGen = 3\n"
                    "MaxUsers = 2\n"
                    "AllowPrematureRecycle = FALSE\n"
                    "AllowCancelImmediateRecycle = FALSE"
                ),
                expected="success",
                invariant="Safety",
                property_name="Settles",
            ),
            TlcCase(
                name="async_ownership_fault_premature_recycle",
                module="AsyncOwnership",
                constants=(
                    "MaxGen = 2\n"
                    "MaxUsers = 1\n"
                    "AllowPrematureRecycle = TRUE\n"
                    "AllowCancelImmediateRecycle = FALSE"
                ),
                expected="safety",
                invariant="Safety",
                property_name=None,
            ),
            TlcCase(
                name="async_ownership_fault_cancel_immediate_recycle",
                module="AsyncOwnership",
                constants=(
                    "MaxGen = 2\n"
                    "MaxUsers = 1\n"
                    "AllowPrematureRecycle = FALSE\n"
                    "AllowCancelImmediateRecycle = TRUE"
                ),
                expected="safety",
                invariant="Safety",
                property_name=None,
            ),
        ]

        with tempfile.TemporaryDirectory(prefix="safecpp-async-tla-") as tmp:
            for case in cases:
                with self.subTest(case=case.name):
                    verdict = run_tlc_case(jar, spec_dir, Path(tmp) / case.name, case)
                    self.assertEqual(verdict, case.expected)


if __name__ == "__main__":
    unittest.main()
