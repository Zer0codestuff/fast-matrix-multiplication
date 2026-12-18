"""Independent readback of serialized SMT constraints. Unknown never excludes."""
from pathlib import Path
import argparse,gzip,json,hashlib
import z3
if __name__=="__main__":
 p=argparse.ArgumentParser()
 p.add_argument('--prefix',default='C-FMM-62-v4-final')
 p.add_argument('--logic',default='QF_FD');p.add_argument('--out',required=True)
 p.add_argument('--timeout',type=int,default=150000)
 a=p.parse_args()
 res=[]
 for f in sorted(Path('.').glob(a.prefix+'*.smt2.gz')):
  d=gzip.decompress(f.read_bytes())
  # Confirms replay depends only on the dump, not on model-building Python.
  s=z3.SolverFor(a.logic) if a.logic else z3.Solver()
  s.set(timeout=a.timeout)
  s.add(z3.parse_smt2_string(d.decode()))
  r=s.check()
  row=dict(file=str(f),logic=a.logic,solver=z3.get_version_string(),sha256=hashlib.sha256(d).hexdigest(),
           clauses=len(s.assertions()),status=str(r))
  if r==z3.unknown:row['reason']=s.reason_unknown()
  res.append(row);print(row,flush=True)
  Path(a.out).write_text(json.dumps(res,indent=2))
