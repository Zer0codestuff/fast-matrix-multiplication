"""Pure Python integer coefficient check, independent of all Hensel and NumPy paths."""
import json,sys
from itertools import product
from pathlib import Path
from fmm_a72_principal_block_slice import data,mk_compact
def main():
  src,pr,*fixtures=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));shape=[range(d) for d in ds]
  used=[]
  for file in fixtures:
    V=json.loads(file.read_bytes());W=V['compact_factors']
    p=V.get('max_modulus',V.get('max_verified_modulus'));assert p and len(W)==13 and V['ids']==ids
    failures=0;worst=0
    for i,j,k in product(*shape):
        e=sum(x[i]*y[j]*z[k] for x,y,z in W)-A[i][j][k]
        failures+=bool(e%p);worst=max(worst,abs(e))
    assert failures==0
    if used:shape0,old0,p0=used[-1]
    used.append((file,W,p))
    print(file.name,p,'verified',ds,'max exact error',worst,flush=True)
  for A,B in zip(used,used[1:]):
    a,V,p=A;b,W,q=B
    if p>q:a,V,p,b,W,q=b,W,q,a,V,p
    assert q%p==0
    print(a.name,b.name,'nested',all((x-y)%p==0 for u,v in zip(V,W) for r,s in zip(u,v) for x,y in zip(r,s)),flush=True)
if __name__=='__main__':main()
