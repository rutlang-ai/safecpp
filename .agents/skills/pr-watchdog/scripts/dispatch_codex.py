#!/usr/bin/env python3
"""Queue one poller event into a persistent Codex coordinator session."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any


MESSAGE_HEADER = (
    "PR watchdog event received. Reconcile all watched PRs, then schedule the required "
    "Sol/Luna work and continue the review/CI/rebase loop. Do not merge."
)
MAX_SUMMARY_FIELD_CHARS = 256
SUMMARY_TOP_LEVEL_KEYS = ("event", "pr", "head_sha", "summary_comment_id", "summary_updated_at")
SUMMARY_DATA_KEYS = ("state", "head_sha", "merge_state_status")
SUMMARY_COUNT_KEYS = (
    "unresolved_threads",
    "reviews",
    "comments",
    "failed_checks",
    "pending_checks",
)


def default_event_dir() -> Path:
    return Path.home() / ".local/state/pr-watchdog/events"


def validate_event_dir(path: Path) -> Path:
    """Resolve event storage and reject paths inside registered git worktrees."""
    resolved_dir = path.expanduser().resolve()
    result = subprocess.run(
        ["git", "worktree", "list", "--porcelain"],
        text=True,
        capture_output=True,
        check=False,
    )
    if result.returncode == 0:
        for line in result.stdout.splitlines():
            if not line.startswith("worktree "):
                continue
            root = Path(line.removeprefix("worktree ")).resolve()
            if resolved_dir == root or root in resolved_dir.parents:
                raise ValueError(f"event directory must be outside git worktrees: {resolved_dir}")
    return resolved_dir


def write_event_file(event_dir: Path, payload_bytes: bytes, digest: str) -> Path:
    """Atomically store the canonical event JSON under a content-addressed filename."""
    existed = event_dir.exists()
    event_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    if not existed:
        os.chmod(event_dir, 0o700)
    target = event_dir / f"{digest}.json"
    fd, tmp_name = tempfile.mkstemp(prefix=f".{digest}.", suffix=".tmp", dir=event_dir)
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(payload_bytes)
        os.replace(tmp_path, target)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise
    return target


def sanitize_scalar(value: Any) -> tuple[bool, Any]:
    if value is None or isinstance(value, (bool, int, float)):
        return True, value
    if isinstance(value, str):
        if len(value) > MAX_SUMMARY_FIELD_CHARS:
            return True, value[:MAX_SUMMARY_FIELD_CHARS] + "..."
        return True, value
    return False, None


def summarize_event(event: Any, event_path: Path, digest: str, payload_bytes: int) -> dict[str, Any]:
    summary: dict[str, Any] = {
        "event_path": str(event_path),
        "event_sha256": digest,
        "payload_bytes": payload_bytes,
    }
    if isinstance(event, dict):
        for key in SUMMARY_TOP_LEVEL_KEYS:
            if key in event:
                keep, sanitized = sanitize_scalar(event[key])
                if keep:
                    summary[key] = sanitized
        data = event.get("data")
        if isinstance(data, dict):
            for key in SUMMARY_DATA_KEYS:
                if key in data and key not in summary:
                    keep, sanitized = sanitize_scalar(data[key])
                    if keep:
                        summary[key] = sanitized
            counts: dict[str, int] = {}
            for key in SUMMARY_COUNT_KEYS:
                items = data.get(key)
                if isinstance(items, list):
                    counts[key] = len(items)
            if counts:
                summary["counts"] = counts
    return summary


def build_message(event: Any, event_dir: Path) -> str:
    canonical_json = json.dumps(event, ensure_ascii=False, sort_keys=True) + "\n"
    payload_bytes = canonical_json.encode("utf-8")
    digest = hashlib.sha256(payload_bytes).hexdigest()
    event_path = write_event_file(event_dir, payload_bytes, digest)
    summary = summarize_event(event, event_path, digest, len(payload_bytes))
    return (
        f"{MESSAGE_HEADER}\n"
        "Read the full JSON event from event_path before acting.\n"
        f"Event summary:\n{json.dumps(summary, ensure_ascii=False, sort_keys=True)}"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thread", required=True, help="persistent Codex session UUID or exact name")
    parser.add_argument(
        "--event-dir",
        type=Path,
        default=default_event_dir(),
        help="directory outside git worktrees for canonical JSON event files",
    )
    args = parser.parse_args()
    payload = sys.stdin.read().strip()
    if not payload:
        parser.error("expected one JSON event on stdin")
    try:
        event = json.loads(payload)
    except json.JSONDecodeError as error:
        parser.error(f"invalid JSON event: {error}")
    try:
        event_dir = validate_event_dir(args.event_dir)
    except ValueError as error:
        parser.error(str(error))
    try:
        message = build_message(event, event_dir)
    except OSError as error:
        print(f"failed to store watchdog event: {error}", file=sys.stderr)
        return 1
    try:
        result = subprocess.run(
            ["codex", "queue", "--thread", args.thread, "--message", message],
            check=False,
        )
    except OSError as error:
        print(f"failed to execute codex queue: {error}", file=sys.stderr)
        return 1
    return result.returncode


if __name__ == "__main__":
    sys.exit(main())
