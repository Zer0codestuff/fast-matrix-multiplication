"""Small rational linear certificate from the exact cubic ideal generator rows."""
import argparse,json,time,math,random,itertools
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
p=argparse.ArgumentParser()
p.add_argument('--tag',required=True)
p.add_argument('--prime',type=int,default=103)
p.add_argument('--scan-cap',type=int,default=13000)
p.add_argument('--random',type=int,default=0)
a=p.parse_args()
Z=json.load(open('FMM-A1180-cubic-minor-seed-full.json'))
R=Z['rows']; n=len(Z['monomials']);P=a.prime
B={};Deps={};used=[];end=n-1;c=None
ix=list(range(len(R)))
if a.random:random.Random(a.random).shuffle(ix)
si=0;ti=time.monotonic()
for t in ix[:a.scan_cap]:
    z={int(i):int(x)%P for i,x in R[t][1]if x%P}
    d=[]
    while z:
        j=min(z)
        if j not in B:
            k=pow(z[j],-1,P)
            B[j]={i:x*k%P for i,x in z.items()}
            Deps[j]=(t,d)
            used.append(j)
            break
        c=z[j]
        d.append(j)
        for k,x in B[j].items():
            w=(z.get(k,0)-c*x)%P
            if w:z[k]=w
            elif k in z:del z[k]
    si+=1
    if end in B:break
print('rows processed',si,'modrank',len(B),'goal',end in B,'time',time.monotonic()-ti,flush=True)
val=None
if end in B:
    seen={end};Q=[end]
    while Q:
        i=Q.pop()
        for j in Deps[i][1]:
            if j not in seen:seen.add(j);Q.append(j)
    ids=[Deps[x][0]for x in sorted(seen)]
    cols=sorted(set(j for i in ids for j,x in R[i][1]))
    q={j:i for i,j in enumerate(cols)}
    T=[[0]*len(ids)for _ in cols]
    for k,i in enumerate(ids):
        for j,x in R[i][1]:T[q[j]][k]=x
    rhs=[int(i==end)for i in cols]
    print('candidate rows',len(ids),'monomials',len(cols),flush=True)
    U=sp.Matrix(T); v=sp.Matrix(rhs)
    inds=list(U.T.rref()[1]);assert len(inds)==len(ids)
    C=fmpq_mat([T[k]for k in inds]).solve(fmpq_mat([[rhs[k]]for k in inds]))
    if fmpq_mat(T)*C==fmpq_mat([[x]for x in rhs]):
        val=[[R[i][0],str(C[j,0])]for j,i in enumerate(ids)if C[j,0]]
        print('VERIFIED PURE CUBIC',len(val),'minors',flush=True)
    else:print('modular support did not lift',flush=True)
with Path(f'FMM-A1181-bridge-active-degree-three-{a.tag}.json').open('x')as file:
    json.dump(dict(prime=P,target=Z['active_variable'],rank=len(B),scanned=si,
                   proved=bool(val),normalized_minors_and_weights=val),file,separators=(',',':'));file.write('\n')
