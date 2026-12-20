"""Scoped complete macro partition of the exact multi-star masks."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import json
from regroup_E35_band_matched import leaves
L=leaves();C=(3,3,2)
X=tuple((i,j,k)for i,j,k in product(*map(range,C))if (i,j)!=(0,0)and (k,i)!=(0,1)and (j,k)!=(1,0));P={q:i for i,q in enumerate(X)};R=[[]for q in X]
N=0
for Z in product(*(range(1,1<<n)for n in C)):
    Q=tuple(tuple(i for i in range(n)if a>>i&1)for n,a in zip(C,Z,strict=True));Y=tuple(product(*Q))
    if not all(q in P for q in Y):continue
    D=[P[q]for q in Y];u=sum(1<<j for j in D);N+=1
    for j in D:R[j].append((u,Q))
def plan(d,m,s):
    A=(2*d,2*d+1,2*d+1);W=((m,m,A[0]-2*m),(2*m-s,s,A[1]-2*m),(2*m,A[2]-2*m));G=[]
    for V in R:
        U=[]
        for u,Q in V:
            Z=tuple(sum(W[k][j]for j in Y)for k,Y in enumerate(Q));r=L[tuple(sorted(Z))];U.append((u,r,Q,Z))
        G.append(U)
    @lru_cache(None)
    def dp(v):
        if not v:return 0,()
        j=(v&-v).bit_length()-1
        e=min((r+dp(v^u)[0],r,u,Q,Z)for u,r,Q,Z in G[j]if not u&~v)
        return e[0],((e[-2],e[-1],e[1]),*dp(v^e[2])[1])
    return dp((1<<len(X))-1)
def run():
    U=[]
    for p in Path.cwd().glob('*_Q_B-E35-OPPOSITE-MULTISTAR-NONLOCAL-*-certificate.json'):
        J=json.loads(p.read_bytes());a,b,c=J['shape'];m=int((J['mask_counts'][2]//2)**.5);s=2*m-J['mask_counts'][0]//m;j=J['rank'];d=a//2
        if J['mask_counts'][1]!=s*2*m:continue
        r,V=plan(d,m,s);W=dict(shape=(a,b,c),d=d,m=m,star_count=s,leaf=j,ordinary=L[a,b,c],macro=r,macro_terms=V,gain=min(r,L[a,b,c])-j,source=p.name)
        print(W,flush=True);U.append(W)
    J=dict(controls=U,valid_cells=len(X),candidate_rectangles=N,scope='same literal physical masks at fair macro geometry; compare also full ordinary price prior to clipping; no unrestricted masked lower bound')
    Path('B-E35-OPPOSITE-MULTISTAR-SAME-MACRO-PRICE.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
