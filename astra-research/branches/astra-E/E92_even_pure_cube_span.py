"""Global pure cubes: conciseness, circuits, and additive rank opportunities."""
import json,sys
from itertools import product
from pathlib import Path
from sympy import Matrix
from E68_even_full_boundary_packets import read,reduce
from edge_pair_collision_beam_open import norm
p=Path(__file__).parent
def run(N):
    D=read(N);S=[];labels=[]
    for (q,k),T0 in sorted(D.items()):
      inds=(24,25)if q=='boundary'else(6,7,8,9)
      for j in inds:
        S.append(T0[j]);labels.append((q,k,j))
    U,n,ind=reduce(S);R=Matrix([tuple(norm(x)[0])for x,*_ in U]);assert R.rank()==n
    mask=R.T.nullspace()
    assert all(norm(a)[0]==norm(b)[0]==norm(c)[0]for a,b,c in U)
    seen=set()
    for r in R.tolist():seen.add(tuple(r))
    J=dict(N=N,terms=len(U),span=n,distinct=len(seen),labels=labels,relations=[[(j,str(x))for j,x in enumerate(v)if x]for v in mask])
    (p/f'E92-EVEN-PURE-CUBES-n{N}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='labels'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
