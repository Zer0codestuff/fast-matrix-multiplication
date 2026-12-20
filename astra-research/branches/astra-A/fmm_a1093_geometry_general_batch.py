"""Learn shared exterior confinement clauses from a whole finite capacity batch."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=1);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--atlas',default='FMM-A1050-second-three-external-capacity-atlas.log')
p.add_argument('--tag',required=True);p.add_argument('--index',type=int,required=True);p.add_argument('--exterior',type=int,default=3);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
def rk(A):
    return flint.nmod_mat((A%101).tolist(),101).rank()
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
rows=json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))
row=rows[a.index] if a.index<len(rows) else json.load(open(f'FMM-A1002-projection-koszul-cuts-e3-offset{a.index}.json'))[0]
C0[tuple(row['helpers'])]=row
H=[dict(helpers=row['helpers'])];R=[row['helpers']]
M=np.array([list(map(int,l.split()[1:]))for l in Path(a.atlas).read_text().splitlines()if l.startswith('CAPACITY ')],dtype=np.int16)
def run(E,H):
    D=E['cuts'];ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=np.zeros((n,len(T[0][u]),len(T[0][v])),dtype=np.int64)
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*np.outer(t[u],t[v])
    X=[]
    for i,z in enumerate(D):X.append(sum((c*Z[j] for j,c in zip(z['J'],z['y'])),np.zeros(Z.shape[1:],dtype=np.int64)))
    C=C0[tuple(E['helpers'])]['cuts']
    GH=np.array([[int(j in z['sup'])for j in range(n)]for z in C],dtype=np.int16)
    capacities=M@GH.T
    dims=Z.shape[1:];A=[]
    for i,z in enumerate(C):
        J=z['J'];r=z['rank']
        for k in range(2):
            N0=np.hstack([X[j]if k==0 else X[j].T for j in J])
            R=rk(N0)
            if R<r:continue
            assert R==r
            N,K=flint.fmpz_mat(N0.T.tolist()).nullspace()
            N=np.array([[int(N[i,j])%101 for i in range(dims[k])]for j in range(K)],dtype=np.int64).reshape(K,dims[k])
            if len(N):A.append(dict(idx=i,side=k,N=N,rank=r,sup=z['sup']))
    A.sort(key=lambda t:(t['rank'],len(t['sup']),t['idx']))
    idx=np.array([z['idx']for z in A],dtype=np.int64)
    targets=np.array([z['rank']-a.exterior for z in A],dtype=np.int16)
    killed=np.zeros(len(M),dtype=bool)
    def obs(m,I0):
        N={(i,k):[]for i in range(n+1)for k in range(2)}
        T={(i,k):[]for i in range(n+1)for k in range(2)}
        for j in I0:
            z=A[j];k=z['side']
            for i in [n,*[j for j in z['sup']if m[j]]]:
                P0=N[i,k];P0.append(z['N']);T[i,k].append(z['idx'])
                r=rk(np.concatenate(P0,axis=0));dim=dims[k]-r
                if dim<(m[i]if i<n else a.exterior):
                    return dict(profile=list(map(int,m)),group=i,side=k,tight=T[i,k],dimension_upper=dim)
        return None
    ids=list(range(len(M)));rng.shuffle(ids)
    proofs=[];unknown=[]
    for i in ids:
        if time.monotonic()>deadline:break
        if killed[i]:continue
        fam=np.flatnonzero(capacities[i,idx]==targets)
        o=obs(M[i],fam)
        if o is None:unknown.append(list(map(int,M[i])));continue
        J=o['tight'];q=np.ones(len(M),dtype=bool)
        for t in J:q&=capacities[:,t]==C[t]['rank']-a.exterior
        if o['group']<n:q&=M[:,o['group']]>o['dimension_upper']
        assert q[i]
        o['newly_excluded_in_batch']=int(np.sum(q&~killed))
        killed|=q;proofs.append(o)
        if len(proofs)%10==0:print('learned',len(proofs),'ruled out',int(killed.sum()),'of',len(M),flush=True)
    print(E['helpers'],'flat',len(A),'proofs',len(proofs),'killed',int(killed.sum()),'all',len(M),'sample_unresolved',len(unknown),flush=True)
    return dict(helpers=E['helpers'],flattenings=len(A),proofs=proofs,unknown=unknown,excluded_in_batch=int(killed.sum()),batch_size=len(M))
out=[]
for E in H:
    if E['helpers']in R:out.append(run(D0[tuple(E['helpers'])],E))
with Path(f'FMM-A1093-geometry-{a.index}-{a.exterior}-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),flush=True)
