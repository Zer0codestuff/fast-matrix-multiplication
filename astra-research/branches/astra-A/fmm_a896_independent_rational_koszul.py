"""Recompute 3-slice Koszul witnesses directly from rational coefficient tensors."""
import argparse,collections,itertools,json
from pathlib import Path
from fractions import Fraction as Q
import flint
p=argparse.ArgumentParser();p.add_argument('source',type=int);p.add_argument('--h',type=int,default=5);a=p.parse_args()
F=json.load(open(f'FMM-A892-quad-common-seed{a.source}-local-model.json'))['template']
G=json.load(open(f'FMM-A895-tied-packet-koszul-source{a.source}-h{a.h}-d7.json'))
def restricted(J):
    X=[]
    for s in 'uvw':
        A=[[Q(x)for x in F[s][j]]for j in J]
        B,r=flint.fmpq_mat([[str(z)for z in R]for R in A]).rref()
        K=[next(j for j in range(len(A[0]))if B[i,j])for i in range(r)]
        X.append([[v[j]for j in K]for v in A])
    return X
def build(J):
    V=restricted(J);D=[len(v[0])for v in V];h=len(J)
    out=collections.Counter()
    for c in range(4):
        for i,j,k,t in itertools.product(range(D[0]),range(D[1]),range(D[2]),range(h)):
            w=V[0][t][i]*V[1][t][j]*V[2][t][k]
            if not w:continue
            if c<3:out[c*D[0]+i,c*D[1]+j,c*D[2]+k]+=w
            else:
                for s,c0 in enumerate([1,-1,-1]):out[c*D[0]+i,s*D[1]+j,c*D[2]+k]+=w*c0
    return out,[4*D[0],3*D[1],4*D[2]]
out=[]
for d in G:
    if not d['closed']:continue
    modr,b,axis,k,w,P=d['best']
    if (k,w)!=(3,1):continue
    if a.h>5 and len(out)>=32:break
    Y,L=build(d['slots']);u,v=[i for i in range(3)if i!=axis]
    M=[[[Q(0) for _ in range(L[v])]for _ in range(L[u])]for _ in range(3)]
    for ijk,t in Y.items():
        for i,z in enumerate(P):
            if z[ijk[axis]]:M[i][ijk[u]][ijk[v]]+=t*z[ijk[axis]]
    K=[]
    for i in range(3):
        for r in range(L[u]):
            R=[]
            for j in range(3):
                if i==j:R.extend([Q(0)]*L[v]);continue
                k=3-i-j;s=1 if (j-i)%3==1 else -1
                R.extend(s*x for x in M[k][r])
            K.append([str(x) for x in R])
    _,er=flint.fmpq_mat(K).rref()
    assert modr<=er and er>2*(4*a.h-1),(modr,er)
    out.append(dict(slots=d['slots'],q_rank=er,mod_rank=modr))
with Path(f'FMM-A896-independent-rational-koszul-source{a.source}-h{a.h}.json').open('x')as f:
    json.dump(out,f,indent=2);f.write('\n')
print('verified Q witnesses',len(out),'ranks',dict(collections.Counter(d['q_rank']for d in out)),flush=True)
