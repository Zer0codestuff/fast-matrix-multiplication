#!/usr/bin/env python3
"""Cold compile every frozen local source against the pinned mathlib cache."""
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
import time

src = pathlib.Path(sys.argv[1]).resolve()
build = pathlib.Path(sys.argv[2]).resolve()
jobs = int(sys.argv[3])
assert jobs >= 1
assert not build.exists(), "Use a fresh build directory; existing build forbidden."
build.mkdir(parents=True)
files = {p.stem: p for p in src.glob("*.lean")}
assert len(files) == 177
env = os.environ.copy()
env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
deps = {}
for name, path in files.items():
    text = path.read_text()
    assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", text), path
    imports = re.findall(r"^import\s+([^\n]+)", text, re.MULTILINE)
    words = [word for line in imports for word in line.split()]
    deps[name] = {word for word in words if word in files}

def compile_one(name):
    p = subprocess.run(
        ["lean", "-o", str(build / (name + ".olean")), str(files[name])],
        cwd=src, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (build / (name + ".log")).write_text(p.stdout)
    if p.returncode:
        raise RuntimeError(f"FAILED {name}\n{p.stdout}")
    if "sorryAx" in p.stdout or "declaration uses 'sorry'" in p.stdout:
        raise RuntimeError(f"Forbidden placeholder in {name}\n{p.stdout}")
    assert (build / (name + ".olean")).is_file()
    return name

start = time.monotonic()
done = set()
pending = set(files)
running = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
    while pending or running:
        ready = sorted(name for name in pending if deps[name] <= done)
        for name in ready:
            if len(running) >= jobs:
                break
            pending.remove(name)
            running[pool.submit(compile_one, name)] = name
        assert running, ("Dependency cycle", pending)
        completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for task in completed:
            name = task.result()
            running.pop(task)
            done.add(name)
            print(f"PASS {len(done):03d}/{len(files)} {name}", flush=True)

assert done == set(files)
audit = (build / "ExactStatementAudit.log").read_text()
expected = "'Brezis.brezis_boundary_blowup_all_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]"
assert expected in audit, audit
assert "sorryAx" not in audit
print(audit.strip())
print(f"ALL_177_MODULES_COLD_COMPILE; EXACT_FULL_STATEMENT_AND_STANDARD_AXIOMS; elapsed={time.monotonic()-start:.3f}s")
