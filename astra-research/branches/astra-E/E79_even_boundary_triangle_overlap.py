"""Look for dependent full-square products at ordinary–boundary triangle joins."""
from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys,json,time
from five_cut_transport import HERE,ROOT,construct
from edge_pair_collision_beam_open import canonical,delta,merge,exchanges,score
from E68_even_full_boundary_packets import reduce,ranks
p=Path(__file__).resolve().parent
def run(n,limit=0):
 U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;D=n//2
 G=U._Lift(n);T=list(U._triangles(G));E=list(U._ordinary_edges(G));B=list(U._boundary_edges(G));C=list(U._center(G));V=list(combinations(range(D+1),3));P=list(combinations(range(D),2))
 assert len(T)==16*len(V)and len(B)==26*D
 tags=[];R=[];tm=time.perf_counter();z=0
 for i,j in [(0,1),(0,2),(1,2),(2,3)]:
    O=list(T[16*V.index((i,j,D)):16*(V.index((i,j,D))+1)])
    D0=B[26*i:26*i+26]+B[26*j:26*j+26]
    uv=[row for aa,row in enumerate(E)] # ordinary edge list lacks 6 at (0,1)
    i0=P.index((i,j))*24-(6 if (i,j)!=(0,1) else 0);k0=18 if(i,j)==(0,1)else 24
    E0=E[i0:i0+k0]
    for name,F0 in [('t',O),('tb_i',O+B[26*i:26*i+26]),('tb_both',O+D0),('tbbe',O+D0+E0),('tbbc',O+D0+C)]:
       A,q,f=reduce(F0);G0=canonical((F(1),*x)for x in A);best=None
       for u in exchanges(G0,False):
          v=merge(u)
          if v is not None:assert not delta(G0,v);best=len(v);break
       s=merge(G0);r=dict(kind=name,pair=[i,j],m=len(A),span=q,merge_immediate=None if s is None else len(s),one_flip=best,initial_shared=Counter((k,len({t[k]for t in G0}))for k in range(1,4)),elapsed=time.perf_counter()-tm)
       if name=='t':r['Koszul'],_=ranks(A,q)
       short={k:v for k,v in r.items()if k!='initial_shared'};print(short,flush=True);R.append(short)
       if best is not None:
          A=(f,G0,v);z+=1
          (p/f'E79-even-n{n}-boundary-triangle-win-{i}-{j}-{name}.json').write_text(json.dumps(dict(basis=f,rank=best,terms=[[str(w),*X]for w,*X in v]),indent=2)+'\n')
 (p/f'E79-even-n{n}-boundary-triangle-overlap.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
