"""Look for a degree-three rank-two obstruction in the 21-space bridge chart."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
import numpy as np
from flint import nmod_mat
ap=argparse.ArgumentParser()
ap.add_argument('--seconds',type=int,default=50)
ap.add_argument('--tag',required=True)
a=ap.parse_args()
A=json.load(open('FMM-A1179-bridge-rank2-residues.json'))
B=A['bridge_basis'];v=A['active']
n=len(B);d,e=15,11
assert n==21
p0=next(i for i,x in enumerate(v)if abs(x)==1)
B=[list(b)if i==p0 else [t-v[i]*v[p0]*q for t,q in zip(b,B[p0])]for i,b in enumerate(B)]
mono=[x for x in itertools.combinations_with_replacement(range(n),3)if x!=(p0,p0,p0)]+[(p0,p0,p0)]
N=len(mono); J={x:i for i,x in enumerate(mono)}
H=[tuple((h,int(b[j]))for h,b in enumerate(B)if b[j])for j in range(d*e)]
C={}
def mul(i,j,k):
    x=tuple(sorted((H[i],H[j],H[k])))
    if x not in C:
        Q={}
        for (u,p),(v,q),(w,r) in itertools.product(*x):
            j=J[tuple(sorted((u,v,w)))]
            Q[j]=Q.get(j,0)+p*q*r
        C[x]=tuple((k,v)for k,v in sorted(Q.items())if v)
    return C[x]
def det(I,K):
    Q={}
    for s,ks in permutations3:
        for i,k in mul(*(e*i+j for i,j in zip(I,(K[k]for k in ks)))):
            Q[i]=Q.get(i,0)+s*k
    if not Q:return ()
    ans=tuple((k,v)for k,v in sorted(Q.items())if v)
    if not ans:return ans
    g=math.gcd(*(v for k,v in ans))
    if ans[0][1]<0:g=-g
    return tuple((k,v//g)for k,v in ans)
permutations3=[((-1)**sum(x>y for i,x in enumerate(p)for y in p[i+1:]),p)
               for p in itertools.permutations(range(3))]
seen={}
start=time.monotonic()
for i,I in enumerate(itertools.combinations(range(d),3)):
    if i%16==0 and time.monotonic()-start>a.seconds:break
    for K in itertools.combinations(range(e),3):
        q=det(I,K)
        if q and q not in seen:seen[q]=[I,K]
else:i=math.comb(d,3)
print('polynomials',len(seen),'rows processed',i,'maxnz',max(map(len,seen)),'target-containing',sum(q[-1][0]==N-1 for q in seen),flush=True)
eq=[]
for q,x in seen.items():
    if len(q)==1 and q[0][0]==N-1:
        eq.append([x,q]);print('PURE MINOR',x,flush=True)
with Path(f'FMM-A1180-cubic-minor-seed-{a.tag}.json').open('x')as file:
    json.dump(dict(monomials=mono,active_variable=p0,rows=[[seen[q],q]for q in sorted(seen,key=lambda k:(len(k),k))],
                   full_rows=i==math.comb(d,3),immediate_powers=eq),file,separators=(',',':'));file.write('\n')
