from itertools import product,permutations
import contextlib,io,json
from pathlib import Path
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
 from F609_radix_lookahead_verify import ld,classical
p=Path(__file__).parent
n=3;edges=((0,1),(1,2),(2,0));mark=(0,6,8);PS=list(permutations(range(n)))
def supp(r):return sum(int(bool(x))<<i for i,x in enumerate(r))
base=[tuple(supp(v) for v in x) for x in ld]
def perm(s,t):
    out=[]
    for r in base:
        rr=[0]*3
        for e,word in zip(edges,r):
            u,v=s[e[0]],s[e[1]]; rev=(u,v) not in edges
            j=edges.index((v,u) if rev else (u,v))
            for k in range(9):
                if not word>>k&1:continue
                a,b=divmod(k,3);a,b=t[u][a],t[v][b]
                rr[j]|=1<<(3*b+a if rev else 3*a+b)
        out.append(tuple(rr))
    return tuple(sorted(out))
def tr(row,q):
    f=0
    for g,v in enumerate(row):
       d=1<<mark[g]
       if q>>(2-g)&1:v&=~d
       if not v:return None
       if v==d:f|=1<<(2-g)
    return f
def mat(t):
    m=np.zeros((8,8),dtype=np.int16)
    for q,r in product(range(8),t):
        j=tr(r,q)
        if j is not None:m[q,j]+=1
    return m
U={tuple(sorted(tuple(supp(v) for v in r) for r in classical(3,()))):None}
for s,t in product(permutations(range(3)),product(PS,repeat=3)):
    U.setdefault(perm(s,t),(s,t))
M=np.array([mat(t) for t in U],dtype=float)
w=np.ones(8)
for m in range(200):
    P=M@w
    opt=np.argmin(P,axis=0)
    w=np.min(P,axis=0)
    w/=w[0]
final=M[opt,np.arange(8),:];reach={0}
while True:
    z=reach|{i for s in reach for i,c in enumerate(final[s]) if c}
    if z==reach:break
    reach=z
ix=sorted(reach)
r=max(abs(np.linalg.eigvals(final[np.ix_(ix,ix)])))
out={'stencils':len(U),'transition_matrices':len(np.unique(M,axis=0)),
     'standard_ternary_candidate_base':float(r),'lookahead_base':11+139**.5,'policy':opt.tolist(),'transition':final.tolist(),
     'all_matrices':np.unique(M,axis=0).astype(int).tolist()}
(p/'F610_TERNARY_COORD_PERM_SCREEN.json').write_text(json.dumps(out,indent=1)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='all_matrices'},indent=1))
