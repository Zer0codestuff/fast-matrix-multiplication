"""Group every raw even-LITA product by the gamma functional that would annihilate it."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from fractions import Fraction as F
from time import perf_counter
import sys,json
from five_cut_transport import HERE,ROOT,construct
def run(n):
 U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;D=n//2
 lift=U._Lift(n);z=U._Form({-1:1});lift.g+=z
 lift.column0=[x+z for x in lift.column0];lift.column1=[x-z for x in lift.column1];lift._adjusted={}
 rr=range(D+1)
 lift.rows={b:[U._Form.sum(lift.weight(k)*lift.entry(b,j,k) for k in rr) for j in rr] for b in (0,3)}
 lift.columns={b:[U._Form.sum(lift.weight(k)*lift.entry(b,k,i) for k in rr) for i in rr] for b in (0,3)}
 tag0=[]
 for tr in combinations(rr,3):
    for i,j,k in permutations(tr):
      for b in (0,3):
        if i<j<k or i>j>k:tag0.append(('cube',(i,j,k),b))
        tag0.append(('tri',(i,j,k),b))
 tag1=[('edge',(i,j),k) for u,v in combinations(range(D),2) for i,j in ((u,v),(v,u)) for k in range(12)]
 tag2=[('border',(i,),k) for i in range(D) for k in range(26)];tag3=[('center',(),k) for k in range(10)]
 Z=[defaultdict(list) for _ in range(3)];t0=perf_counter();S=[]
 for make,tags in ((U._triangles,tag0),(U._ordinary_edges,tag1),(U._boundary_edges,tag2),(U._center,tag3)):
    for g,V in zip(tags,make(lift),strict=True):
      S.append(g)
      for j,A in enumerate(V):
        b=A.numerators.get(-1,0)
        if b:Z[j][tuple(sorted((i,F(-a,b)) for i,a in A.numerators.items() if i>=0 and a))].append(g)
 R=[]
 for j,M in enumerate(Z):
    K=sorted(M,key=lambda q:(-len(M[q]),q));print('d',D,'mode',j,'raw tags',len(S),'distinct gamma targets',len(K),'group multiplicities',dict(sorted(Counter(map(len,M.values())).items())),'best',[M[k] for k in K[:5]],flush=True)
    R.append(dict(mode=j,maximum=max(map(len,M.values())),group_counts=Counter(map(len,M.values())),best=[[M[k],[[i,str(v)] for i,v in k]] for k in K[:12]]))
 (HERE/f'E44-even-gamma-zero-portfolio-n{n}.json').write_text(json.dumps(dict(n=n,raw_tags=len(S),modes=R,elapsed=perf_counter()-t0),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
