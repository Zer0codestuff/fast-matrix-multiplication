"""Finite dimension bound for V-color-preserving quartet refactorizations."""
import argparse,functools,itertools,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--max-rank',type=int,default=10);a=p.parse_args()
@functools.cache
def counts(n):
    return [v for v in itertools.product(range(n+1),repeat=4)if sum(v)<=n and max(v)<=6]
out=[]
for r in range(1,a.max_rank+1):
    best=9999;B=None;C=[]
    for u in range(1,min(24,r)+1):
        for w in range(u,min(24,r)+1):
            if u*w<r:continue
            if 3*(u+w)-4*r>=min(0,best):continue
            y=9999;Y=None
            for U in counts(u):
                for W in counts(w):
                    if tuple(zip(U,W))!=tuple(sorted(zip(U,W))):continue
                    Z=[]
                    for x,z in zip(U,W):
                        q=u-x+w-z-r
                        if x==0:q=max(q,w-z)
                        if z==0:q=max(q,u-x)
                        Z.append(q)
                    k=sum(Z)
                    if k<y:y=k;Y=dict(emode=[u,w],cell_u=U,cell_w=W,price=Z)
            C.append(dict(emode=[u,w],min_delta=y,witness=Y))
            if y<best:best=y;B=Y
    # Skipped profiles had nonnegative bound, or could not beat a negative incumbent.
    best=min(best,0)
    print(r,best,B,flush=True)
    out.append(dict(rank=r,lower_delta=best,witness=B,details=C))
with Path(f'FMM-A898-colored-correction-dimensional-bound-max{a.max_rank}.json').open('x')as f:
    json.dump(out,f,indent=2);f.write('\n')
