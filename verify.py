"""Rebuild the Lean sources and check the axioms of every exported theorem.

Python 3.9+ and Lean 4.28.0, no pip or mathlib packages.
By default no compiled files from the working tree are used.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FILES = [Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json")]
SOURCES = [Path("OddPerfect.lean")] + sorted(
    p.relative_to(ROOT) for p in (ROOT / "OddPerfect").glob("*.lean"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KEY = ["theorem51_general", "theorem51_linear", "theorem51_square", "theorem51_non_linear",
       "no_double_return", "short_return_estimates", "theorem61", "theorem61_593",
       "consequences", "corollary71", "g3_bound", "radical_reduction", "caseII", "caseIII", "pair_reductions", "second_external",
       "theorem81_general", "theorem91_g3", "growth0", "growth1", "growth2", "growth3",
       "lemma63_two", "lemma63_minima", "caseI", "last_target"]
ENV = os.environ.copy()
ENV.pop("LEAN_PATH", None)
ENV.pop("LEAN_SRC_PATH", None)
ENV["NO_COLOR"] = "1"


def run(work, *argv):
    proc = subprocess.run(argv, cwd=work, env=ENV, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    try:
        result = proc.stdout.decode("utf-8")
    except UnicodeDecodeError:
        result = proc.stdout.decode("mbcs" if os.name == "nt" else "utf-8", errors="replace")
    if proc.returncode:
        sys.exit(result + "\nFailed: " + " ".join(argv))
    return result.strip().replace("\r\n", "\n")


def verify(work, clean):
    names = []
    private = 0
    hashes = []
    for p in FILES + SOURCES:
        data = (ROOT / p).read_bytes()
        hashes.append(hashlib.sha256(data).hexdigest() + "  " + p.as_posix())
        if clean:
            (work / p).parent.mkdir(parents=True, exist_ok=True)
            (work / p).write_bytes(data)
        if p not in SOURCES:
            continue
        source = data.decode("utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by)\b", source):
            sys.exit("Review unexpected declaration or placeholder in " + str(p))
        names += re.findall(r"^theorem\s+(\S+)", source, re.M)
        private += len(re.findall(r"^private theorem\s+", source, re.M))
    if len(names) != len(set(names)) or not set(KEY) <= set(names):
        sys.exit("Missing or duplicate theorem name")
    version = run(work, "lake", "env", "lean", "--version")
    if "version 4.28.0," not in version:
        sys.exit("Expected Lean 4.28.0, got " + version)
    print("Building", len(SOURCES), "modules...", flush=True)
    build = run(work, "lake", "build")
    if re.search(r"(?:warning|error):", build, re.I):
        sys.exit(build)
    print("Checking", len(names), "exported theorems...", flush=True)
    checks = ["import OddPerfect", "", "set_option format.width 140", "open OPN", ""]
    checks += ["#check OPN." + n for n in KEY]
    checks += ["#print OPN.OddPerfect", "#print OPN.Exact", "#print OPN.Prime", "#print OPN.divisors",
               "#print OPN.primeTest", "#print OPN.primeList", "#print OPN.mulList",
               "#print OPN.rad", "#print OPN.sigma", "#print OPN.Target", "#print OPN.Growth", "#print OPN.B8"]
    checks += ["", *("#print axioms OPN." + n for n in names), ""]
    audit_text = "\n".join(checks)
    (work / "Audit.lean").write_bytes(audit_text.encode())
    out = run(work, "lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    reports = dict(re.findall(
        r"'OPN\.([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out))
    missing = sorted(set(names) - reports.keys())
    if missing:
        sys.exit("Axiom report missing for " + repr(missing[:5]) + "\n" + out[:2400])
    used = {x.strip() for row in reports.values() for x in row.split(",") if x.strip()}
    if used - ALLOWED:
        sys.exit("Unexpected axioms: " + repr(used - ALLOWED))
    report = "\n".join([
        "Odd perfect numbers / Lean proof audit", "=" * 40, version, "",
        "PASS: " + ("clean source-only build" if clean else "incremental build"),
        f"Modules: {len(SOURCES)}. Public theorems: {len(names)}. Private theorems: {private}.",
        f"Axioms inspected: {len(reports)} / {len(names)} exported theorems.",
        "Axioms used: " + ", ".join(sorted(used)), "Unexpected axioms: none.",
        "A hypothesis in a theorem type is not an axiom. Check the signatures below.",
        "Theorem 6.1 first bound (theorem61) only assumes OddPerfect n. The 593/1000 version uses 10^1500 < n.",
        "Corollary 7.1 also takes the upper estimate [N03] as an explicit argument.",
        "This is a partial formalization. It does not prove nonexistence of odd perfect numbers.",
        "", "BUILD", build, "", "SIGNATURES AND AXIOMS", out,
        "", "SHA256 OF BUILD INPUTS", *hashes, ""])
    if clean:
        (ROOT / "Audit.lean").write_bytes(audit_text.encode())
    (ROOT / "verification.txt").write_bytes(report.encode())
    print("\n".join(report.splitlines()[:9]))


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser()
    parser.add_argument("--incremental", action="store_true", help="Use local Lake cache")
    args = parser.parse_args()
    if not shutil.which("lake"):
        sys.exit("Install Lean via elan or put the Lean 4.28.0 bin directory on PATH.")
    if args.incremental:
        verify(ROOT, False)
    else:
        with tempfile.TemporaryDirectory(prefix="opn-audit-") as temp:
            verify(Path(temp), True)
