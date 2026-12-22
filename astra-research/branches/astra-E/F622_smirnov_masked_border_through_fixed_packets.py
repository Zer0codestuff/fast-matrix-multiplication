#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as Q
import hashlib,json,re
import numpy as np
P=Path(__file__).parent
raw=P/'../astra-A/tmp/apa/smirnov333-20-182-approx'
def parse(s):
 R={}
 for m in s.strip('()').split('+'):
    z=re.fullmatch(r'(-?)([0-9]*)(x(?:[0-9]+)?i?)?',m);assert z,s
    sign,q,x=z.groups()
    k=int((x or 'x0')[1:].rstrip('i')or '1')*(-1 if x and x.endswith('i')else 1)
    c=int(q or '1')*(-1 if sign else 1)
    R[k]=R.get(k,0)+c
 return [(k,c)for k,c in sorted(R.items())if c]
def load(path,b):
 A=[[]]
 for l in path.read_text().splitlines():
    if l.startswith('#'):
        if A[-1]:A.append([])
    elif l.strip():A[-1].append([parse(x)for x in l.split()])
 if not A[-1]:A.pop()
 assert len(A)==3 and all(len(q)==b*b for q in A)
 return [(u,v,tuple(w[b*i+j] for j,i in product(range(b),repeat=2))) for u,v,w in zip(*(list(zip(*U))for U in A))]
def coefs(T,b):
 Y=defaultdict(Counter)
 for Z in T:
    U=[[(i,t)for i,t in enumerate(x)if t]for x in Z]
    for (i,u),(j,v),(k,w)in product(*U):
        for (a,x),(d,y),(c,z)in product(u,v,w):Y[a+d+c][i,j,k]+=x*y*z
 return {d:{k:x for k,x in C.items()if x}for d,C in Y.items()if any(C.values())}
def canonical(b):
 return {(i*b+k,k*b+j,j*b+i):1 for i,k,j in product(range(b),repeat=3)}
def rows(T,marker):
 R=[[0]*8 for q in range(8)]
 for q in range(8):
    for Z in T:
       ms=sum((f==1<<m)<<(2-g) for g,(f,m) in enumerate(zip(Z,marker)))
       if not ms&q:R[q][ms]+=1
 return R
def reachable(R):
 H={0}
 while True:
    J=H|{j for i in H for j,w in enumerate(R[i]) if w}
    if J==H:return sorted(H)
    H=J
def census(T,b,lit):
 def mask(f):return sum(1<<i for i,q in enumerate(f) if q)
 T=[tuple(mask(f) for f in t) for t in T]
 opt=1e9;best=None;small=[]
 for m in product(range(b*b),repeat=3):
    d=[divmod(q,b) for q in m]
    if lit and any(d[k][1]==d[(k+1)%3][0] for k in range(3)):continue
    R=rows(T,m);X=reachable(R)
    M=np.array(R)[np.ix_(X,X)]
    v=max(abs(np.linalg.eigvals(M)))
    if v<opt-1e-10:opt=v;best=(m,R,X)
    small.append(v)
 return float(opt),best,len(small),int(sum(v<len(T)-1e-10 for v in small))
def embed(a,c,b):return b*b*(a//b)+(a%b)*b+(c//b)*b*b*b+(c%b)
def flat(T,b,r=None):
 out=[]
 def xx(u,v,Z):
    U=[[] for p in range(b**4)]
    for i,f in enumerate(u):
        for j,g in enumerate(v):
           # top-digit outer i, low-digit inner j, row-major in both physical indices
           row=b*(i//b)+j//b;col=b*(i%b)+j%b
           c=Counter()
           for (a,d),(e,f0) in product(f,g):c[a+e]+=d*f0*(Z**e)
           U[row*b*b+col]=sorted((a,x) for a,x in c.items() if x)
    return tuple(U)
 for i,o in enumerate(T):
    Z=Q(2) if i==r else Q(1)
    for u in T:out.append(tuple(xx(a,b0,Z) for a,b0 in zip(o,u)))
 return out
T=load(raw,3);c=coefs(T,3)
assert min(c)==0 and c[0]==canonical(3) and len(T)==20
ordinary=census(T,3,True)
F=flat(T,3);C=coefs(F,9)
assert min(C)==0 and C[0]==canonical(9)
broken=coefs(flat(T,3,0),9)
zmin=min(broken);assert zmin==-5 and broken[0]!=canonical(9)
new=sorted(set(broken[0])|set(canonical(9)))
diff=[(i,str(broken[0].get(i,0)-canonical(9).get(i,0))) for i in new if broken[0].get(i,0)!=canonical(9).get(i,0)]
poles=sorted((a,str(w)) for a,w in broken[zmin].items())
out=dict(source='https://raw.githubusercontent.com/arbenson/fast-matmul/132358be7a6a/codegen/algorithms/smirnov333-20-182-approx',
         sha=hashlib.sha256(raw.read_bytes()).hexdigest(),local_degrees={e:len(x) for e,x in c.items()},
         ordinary_scout=ordinary,uniform_9_shape_degrees={e:len(x) for e,x in C.items()},
         one_child_parameter_rescale_first_pole=[zmin,poles[0]],one_child_parameter_rescale_constant_diff=[len(diff),diff[0]])
(P/'F622_SMIRNOV_FIXED_PACKET_AND_INDEPENDENT_BRANCH_FAILURE.json').write_text(json.dumps(out,indent=1)+'\n')
print(ordinary,zmin,poles[0],len(diff),diff[0])
