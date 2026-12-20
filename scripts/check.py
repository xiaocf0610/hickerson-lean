"""Run the lightweight repository checks or all independent numerical checks.

The Lean build has its own entry point in proof/formal/verify.py.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "proof"
NUMERICAL = PROOF / "output" / "submission" / "verification"


def check_manifest(base: Path) -> None:
    """Check all digests and keep every listed file under the intended root."""
    seen: set[Path] = set()
    for line in (base / "SHA256SUMS").read_text("utf-8").splitlines():
        digest, relative = line.split("  ", 1)
        path = (base / relative).resolve(strict=True)
        if not path.is_relative_to(base) or path in seen:
            raise ValueError(f"Invalid or duplicate path in manifest: {relative}")
        seen.add(path)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {relative}")
    if not seen:
        raise ValueError(f"Empty manifest under {base}")
    # In a checkout, catch newly tracked proof files missing from the manifest.
    # Extracted source archives still work with Python alone.
    if base == PROOF and (ROOT / ".git").exists() and shutil.which("git"):
        tracked = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "proof/"], cwd=ROOT
        ).decode("utf-8").split("\0")
        listed = {path.relative_to(ROOT).as_posix() for path in seen}
        missing = set(tracked) - listed - {"", "proof/SHA256SUMS"}
        if missing:
            raise ValueError(f"Unlisted proof files: {sorted(missing)}")
    print(f"Verified {len(seen)} checksums under {base.name}", flush=True)


def check_links() -> None:
    """Check local documentation links, including Lean line-number anchors."""
    pages = ("README.md", "README.zh-CN.md", "LICENSING.md", "proof/README.md",
             "proof/README-zh.md", "proof/proof-map.md", "proof/paper-index.md")
    count = 0
    for page in pages:
        src = ROOT / page
        for ref in re.findall(r"\]\(([^)]+)\)", src.read_text("utf-8")):
            if ref.startswith(("https://", "http://", "#")):
                continue
            name, _, anchor = ref.partition("#")
            path = (src.parent / name).resolve()
            if not path.is_relative_to(ROOT) or not path.exists():
                raise ValueError(f"{page} links to an invalid path: {ref}")
            if re.fullmatch(r"L[0-9]+", anchor):
                if not 1 <= int(anchor[1:]) <= len(path.read_text("utf-8").splitlines()):
                    raise ValueError(f"{page} links to an invalid line: {ref}")
            count += 1
    print(f"Checked {count} local links", flush=True)


def check_index() -> None:
    """Match the paper index to source declarations, including qualified names."""
    index = (PROOF / "paper-index.md").read_text("utf-8")
    entries = re.findall(
        r"^\| [1-7] / [^|]*\| \x60([^\x60]+)\x60 \| \[[^]]+\]\(([^#]+)#L(\d+)\)",
        index, re.MULTILINE,
    )
    if len(entries) != 47 or len({name for name, _, _ in entries}) != 47:
        raise ValueError("Expected 47 distinct entries in the declaration index")
    for name, relative, lineno in entries:
        source = (PROOF / relative).resolve()
        if not source.is_relative_to(PROOF / "formal"):
            raise ValueError(relative)
        line = source.read_text("utf-8").splitlines()[int(lineno) - 1]
        m = re.match(r"\s*(?:protected )?(?:theorem|lemma|def)\s+(\S+)", line)
        if not m or not (name == m[1] or name.endswith("." + m[1])):
            raise ValueError(f"Check {name} in {relative} at line {lineno}")
    print(f"Located {len(entries)} declarations in the formal sources", flush=True)


def run(script: Path, *args: str) -> None:
    print(f"Running {script.name}", flush=True)
    subprocess.run([sys.executable, "-B", "-X", "utf8", script.name, *args],
                   cwd=script.parent, check=True)


def main() -> None:
    if sys.version_info < (3, 10) or not __debug__:
        raise RuntimeError("Use Python 3.10 or later without optimization")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="include coverage, residue exclusion and list regeneration")
    args = parser.parse_args()
    check_manifest(ROOT)
    check_manifest(PROOF)
    check_links()
    check_index()
    if args.full:
        run(PROOF / "crosscheck.py", "--regenerate")
    else:
        for name in ("local", "bounds", "small"):
            run(NUMERICAL / f"{name}.py")
    print("Repository checks passed. Run proof/formal/verify.py for the Lean build.")


if __name__ == "__main__":
    main()
