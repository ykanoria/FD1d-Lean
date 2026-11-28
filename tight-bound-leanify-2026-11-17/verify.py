#!/usr/bin/env python3
"""Build FD1d, audit theorem dependencies, and record reproducible source hashes."""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "verification"


def run(command, log_name):
    print("Running " + " ".join(command), flush=True)
    with (OUTPUT / log_name).open("w") as log:
        result = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        print((OUTPUT / log_name).read_text())
        raise SystemExit(result.returncode)


def local_imports():
    """Include every project module and its transitive local FD1D dependencies."""
    pending = [ROOT / "TightBound.lean", ROOT / "Audit.lean"]
    pending += sorted((ROOT / "TightBound").glob("*.lean"))
    seen = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        for module in re.findall(r"^\s*import\s+([\w.]+)", path.read_text(), re.MULTILINE):
            if module.startswith("TightBound"):
                pending.append(ROOT / (module.replace(".", "/") + ".lean"))
            elif module.startswith("FD1D"):
                pending.append(ROOT.parent / (module.replace(".", "/") + ".lean"))
    return seen


def main():
    OUTPUT.mkdir(exist_ok=True)
    # Remove any prior success marker so a failed rerun cannot look successful.
    result_path = OUTPUT / "result.json"
    result_path.unlink(missing_ok=True)
    run(["lake", "env", "lean", "--version"], "lean-version.log")
    run(["lake", "build"], "build.log")
    run(["lake", "env", "lean", "--trust=0", "Audit.lean"], "axioms.log")

    # A conservative source check supplements the transitive axiom audit.
    for path in sorted((ROOT / "TightBound").glob("*.lean")) + [ROOT / "TightBound.lean"]:
        for line_no, line in enumerate(path.read_text().splitlines(), 1):
            if re.search(r"\b(sorry|admit|axiom|unsafe)\b", line):
                raise SystemExit(f"Forbidden proof marker: {path}:{line_no}: {line}")

    files = local_imports()
    files.update(ROOT / name for name in (
        "lean-toolchain", "lakefile.lean", "lake-manifest.json",
        "mor-skeleton/main.tex", "verify.py",
    ))
    hashes = {}
    for path in sorted(files):
        key = path.relative_to(ROOT.parent).as_posix()
        hashes[key] = hashlib.sha256(path.read_bytes()).hexdigest()
    (OUTPUT / "source-hashes.json").write_text(json.dumps(hashes, indent=2) + "\n")
    result = {
        "status": "passed",
        "completed_utc": datetime.now(timezone.utc).isoformat(),
        "source_files_hashed": len(hashes),
        "manuscript_sha256": hashlib.sha256((ROOT / "mor-skeleton/main.tex").read_bytes()).hexdigest(),
        "build": "lake build",
        "audit": "lake env lean --trust=0 Audit.lean",
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "project_proof_marker_scan": "passed",
    }
    result_path.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Verification passed; logs and {len(hashes)} source hashes saved in {OUTPUT}.")


if __name__ == "__main__":
    main()
