"""Find the first subtemplates whose four-channel pack is not flattening-tight."""
import argparse,collections,itertools,json,math
from pathlib import Path
from fractions import Fraction as Q
import flint
p=argparse.ArgumentParser();p.add_argument('source',type=int);p.add_argument('--max',type=int,default=7);a=p.parse_args()
F=json.load(open(f'FMM-A892-quad-common-seed{a.source}-local-model.json'))['template']
G=[]
for k in 'uvw':
    R=[]
    for v in F[k]:
        v=[Q(x)for x in v];d=math.lcm(*(x.denominator for x in v))
        R.append([int(x*d)for x in v])
    G.append(R)
def rank(i,J):
    return flint.fmpz_mat([G[i][j]for j in J]).rank()
def project(d,K):
    mat=flint.fmpq_mat([[str(Q(x))for x in v]for v in [F[d][j]for j in K]])
    S,r=mat.rref()
    L=[next(j for j in range(mat.ncols())if S[i,j])for i in range(r)]
    return [[Q(F[d][i][j])for j in L]for i in K]
def tflat(S,k):
    d=len(S[k][0]);u,v=[i for i in range(3)if i!=k]
    m=len(S[u][0]);n=len(S[v][0]);A=[[Q(0)for _ in range(m*n)]for _ in range(d)]
    for s in range(len(S[0])):
        for i,j,z in itertools.product(range(d),range(m),range(n)):A[i][j*n+z]+=S[k][s][i]*S[u][s][j]*S[v][s][z]
    _,r=flint.fmpq_mat([[str(x)for x in w]for w in A]).rref()
    return r
states=[]
for h in range(2,a.max+1):
    P=collections.Counter();I=[]
    for J in itertools.combinations(range(15),h):
        U=rank(0,J);W=rank(2,J)
        if max(U,W)==h:continue
        V=rank(1,J);A=[project(d,J)for d in 'uvw'];T=[tflat(A,k)for k in range(3)]
        P[(U,V,W,*T)]+=1
        I.append(dict(slots=J,linear=[U,V,W],tensor=T))
    print(h,len(I),dict(P),flush=True)
    states.append(dict(h=h,candidates=I,counts=[[*s,n]for s,n in sorted(P.items())]))
with Path(f'FMM-A893-joint-template-packet-census-source{a.source}.json').open('x')as f:
    json.dump(states,f,indent=2);f.write('\n')
