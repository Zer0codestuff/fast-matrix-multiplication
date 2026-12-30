"""Fresh, serial proof-source replay. Run inside the pinned Lake environment."""
from pathlib import Path
import hashlib, os, subprocess, tempfile
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
def run(args,**kw):
    return subprocess.run(args,check=True,**kw)
version=run(["lean","--version"],capture_output=True,text=True).stdout
assert "f0762daa887268d43a6198ba4c4eed7f8e3ad59b" in version,version
rev=run(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],capture_output=True,text=True).stdout.strip()
assert rev=="bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04",rev
for line in (ROOT/"SOURCE-SHA256.txt").read_text().splitlines():
    digest,name=line.split(maxsplit=1)
    assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
out=Path(tempfile.mkdtemp(prefix="m3-foundation-replay-",dir=ROOT))
env=os.environ.copy()
env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
for module in (ROOT/"MODULES.txt").read_text().splitlines():
    if not module: continue
    rel=Path(*module.split("."))
    dst=out/rel.with_suffix(".olean")
    dst.parent.mkdir(parents=True,exist_ok=True)
    print("Checking",module,flush=True)
    run(["lean","-j1","-M2048","-R",str(ROOT/"src"),"-o",str(dst),str(ROOT/"src"/rel.with_suffix(".lean"))],env=env)
for file in ("UpstreamAudit.lean","StrongPointcapAudit.lean"):
    run(["lean","-j1","-M3072","--run",str(ROOT/"audit"/file)],env=env)
print("Local foundational replay completed:",out)
