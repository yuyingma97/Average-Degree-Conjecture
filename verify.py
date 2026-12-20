"""Verify the entire project with Lean 4.19.0 and the pinned Mathlib.
Run from the source directory with 'lake env python verify.py'.
No previously compiled project object is used. Python 3.10+.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
ORDER = ["MinimumAverageDegree","Ex","PaperResults","FirstRule","RuleTwo","Conclusion","Triangles","MultiFanFull","KiersteadSum","Admissible","Connectivity","TreePools"]
JOBS = max(1, int(os.environ.get("LEAN_JOBS", "2")))
os.chdir(ROOT)
sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace", line_buffering=True)
env = os.environ.copy()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args):
    p = subprocess.run(["lean", *args], env=env, cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="strict")
    if p.returncode or "error:" in p.stdout:
        print(p.stdout)
        raise SystemExit(f"Lean failed on {args}")
    return p.stdout

def source_check():
    names = set(ORDER + ["AvgDeg", "Replay"])
    assert names == {p.stem for p in ROOT.glob("*.lean")}, "Unexpected source list"
    seen = set()
    blocked = re.compile(r"\b(sorry|admit|native_decide|sorryAx|implemented_by|extern)\b|^\s*(?:axiom|constant|unsafe)\s", re.M)
    for m in ORDER + ["AvgDeg", "Replay"]:
        src = Path(m + ".lean")
        code = src.read_text(encoding="utf-8-sig")
        if blocked.search(code):
            raise SystemExit(f"Unapproved proof shortcut in {src.name}")
        if m != "Replay":
            for imp in re.findall(r"^import\s+([\w.]+)", code, re.M):
                if imp not in seen and not (m == ORDER[0] and imp.startswith("Mathlib.")):
                    raise SystemExit(f"Unexpected import {imp} in {src.name}")
        print("SHA256", src.name, digest(src))
        seen.add(m)
    print("Source screen passed.")

def build(module):
    return run(["-j2", "-o", str(out/(module+".olean")), module+".lean"])

def report(module, result):
    print("PASS", module + ".lean")
    if result.strip():
        print(result.strip())

if __name__ == "__main__":
    print(run(["--version"]).strip())
    source_check()
    with tempfile.TemporaryDirectory(prefix="avgdeg-", ignore_cleanup_errors=True) as folder:
        out = Path(folder)
        env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
        built = set()
        deps = {m: set(re.findall(r"^import\s+([\w.]+)", Path(m+".lean").read_text(encoding="utf-8"), re.M)) & set(ORDER) for m in ORDER}
        with ThreadPoolExecutor(max_workers=JOBS) as pool:
            while len(built) < len(ORDER):
                ready = [m for m in ORDER if m not in built and deps[m] <= built]
                if not ready:
                    raise SystemExit("Cycle in imports")
                for m, result in zip(ready, pool.map(build, ready)):
                    report(m, result)
                    built.add(m)
        print("BEGIN PUBLIC STATEMENTS")
        report("AvgDeg", build("AvgDeg"))
        print("END PUBLIC STATEMENTS")
        print("BEGIN KERNEL REPLAY")
        result = run(["-j2", "--run", "Replay.lean", *[str(out/(m+".olean")) for m in ORDER]])
        print(result.strip())
        if "Replay and axiom audit passed." not in result:
            raise SystemExit("Replay incomplete")
        print("ALL CHECKS PASSED")

