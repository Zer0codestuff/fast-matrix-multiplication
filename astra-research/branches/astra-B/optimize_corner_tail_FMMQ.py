"""Exact singleton/small-support annihilation under multiple tail coordinate deletions."""
from pathlib import Path
from itertools import product,combinations
from random import Random
from functools import cache
from collections import defaultdict
import sys,time,gzip,json
from install_E51_column_aggregate import load,read
HERE=Path(__file__).resolve().parent

def run(name):
    t0=time.monotonic();p=Path(name);D=[defaultdict(int)for _ in range(3)]
    with gzip.open(p,'rt')as f:
        S,r=load(f)
        for t,line in enumerate(f):
            _,Z=read(line);v=1<<t
            for q,W in enumerate(Z):
                s=S[(q+1)%3];U=tuple(sorted({i//s for i,c in W}));V=tuple(sorted({i%s for i,c in W}))
                if len(U)<=3 and len(V)<=3:D[q][U,V]|=v
    seed=Random(519700+S[0]);single_data=json.loads((HERE/'B-E51-CORNER-SINGLETON-ALL-MASKS.json').read_text())
    known=next(x for x in single_data if x['path']==p.name)
    @cache
    def subset(X):return tuple(V for p in range(1,len(X)+1)for V in combinations(X,p))
    @cache
    def hits(q,U,V):
        X=0
        for a,b in product(subset(U),subset(V)):X|=D[q].get((a,b),0)
        return X
    def score(V,M):
        X=0
        for q in M:X|=hits(q,V[q],V[(q+1)%3])
        return X.bit_count()
    def hill(X,M):
        X=tuple(X);cur=score(X,M)
        for _ in range(10):
            L=list(X);c0=cur;y=None
            for a,U in enumerate(X):
                if a not in used:continue
                for x in U:
                    R=set(U)-{x}
                    for w in range(S[a]):
                        if w in U:continue
                        L[a]=tuple(sorted(R|{w}));c=score(L,M)
                        if c>c0:c0=c;y=tuple(L)
                    L[a]=U
            if y is None:return cur,X
            X,cur=y,c0
        return cur,X
    out=[]
    for q in known['masks']:
        M=tuple(q['mask']);used=set(M)|{(i+1)%3 for i in M};single=q['best_tail']
        for sizes in product(*(range(1,4)if j in used else (1,)for j in range(3))):
            seeds=[tuple(tuple(sorted({x,*seed.sample([i for i in range(S[j])if i!=x],sizes[j]-1)}))for j,x in enumerate(single))for _ in range(4)]
            seeds.extend(tuple(tuple(sorted(seed.sample(range(S[j]),sizes[j])))for j in range(3))for _ in range(6))
            seeds.extend(tuple(tuple(range(S[j]-sizes[j],S[j]))for j in range(3))for _ in range(1))
            s,X=max(hill(z,M)for z in seeds)
            out.append(dict(mask=M,sizes=sizes,tail_sets=X,savings=s,rank=r-s));print(out[-1],flush=True)
    path=HERE/(p.name.removesuffix('.txt.gz')+'-multi-tail-corners.json')
    path.write_text(json.dumps(dict(source=p.name,shape=S,original=r,bounds=out,secs=time.monotonic()-t0,scope='proved term omission after exact coefficient-subset projection; greedy endpoint search, not optimality'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
