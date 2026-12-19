"""Transactional exact A→B→C triple-pivot replication in the three-axis witness."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
from collections import defaultdict
from flint import fmpq_mat
from time import perf_counter
from math import lcm
import sys,json,gzip,hashlib
from merge_weighted_pairs_exact import load,read,normalize
p=Path(__file__).resolve().parent
def run(path,K):
 t0=perf_counter();tag0=json.load(open(str(path).removesuffix('.txt.gz')+'-tags.json'))
 def canon(g):k,v,r=g;v=tuple(v);return (k,min(v[i:]+v[:i] for i in range(3)),r) if k=='cube' else (k,v,r)
 tags=list(map(canon,tag0))
 with gzip.open(path,'rt') as s:S,n=load(s);R={g:(w,[dict(u) for u in V]) for g,(w,V) in zip(tags,map(read,s),strict=True)}
 S=list(map(int,S));n0=len(R);assert n0==n
 J=json.load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));checks=[];recipe=[]
 for mode,K0 in enumerate(K):
    count=0;rows=0;kill=0;U,V=(mode+1)%3,(mode+2)%3
    for Q in combinations(K0,3):
      for W in J:
        tr=lambda g: canon((g[0],tuple(Q[i] for i in g[1]),g[2]))
        pure=[tr(g) for g,c in W['terms'] if g[0]!='edge'];all0=[tr(g) for g,c in W['terms']]
        p0=next(g for g in pure if g[0]=='cube' and g[2]==0)
        if mode==1:p0=next(g for g in pure if g[0]=='cube' and g[2]==1)
        if mode==2:p0=next(g for g in pure if g[0]=='tri' and g[2]==1)
        X=[g for g in (all0 if mode==0 else pure) if g in R]
        assert p0 in X,(mode,p0,X);X.remove(p0);X.append(p0)
        T=[{(i,j):a*b for (i,a),(j,b) in product(R[g][1][U].items(),R[g][1][V].items())} for g in X]
        I=sorted(set().union(*T));A=fmpq_mat([[D.get(r,0) for D in T] for r in I]);B,r=A.rref();free=set(range(len(X)))-{next(k for k in range(len(X)) if B[h,k]) for h in range(r)}
        p1=len(X)-1;assert p1 in free,(mode,p0,free)
        a=lambda q:F(int(q.numerator),int(q.denominator));H={p1:F(1)}
        for j in range(r):
           i=next(k for k in range(len(X)) if B[j,k]);v=-a(B[j,p1])
           if v:H[i]=v
        assert all(not sum(D.get(r,0)*H.get(i,F(0)) for i,D in enumerate(T)) for r in I)
        w,V0=R.pop(p0);C=V0[mode]
        for j,v in H.items():
            g=X[j]
            if j==p1:continue
            u,V1=R[g];N=defaultdict(F,{i:u*c for i,c in V1[mode].items()})
            for i,c in C.items():N[i]-=v*w*c
            N={i:c for i,c in N.items() if c}
            if not N:R.pop(g);kill+=1;continue
            u,U0=normalize(N);V1[mode]=dict(U0);R[g]=u,V1
        rows+=len(I);count+=1;recipe.append(dict(mode=mode,pivot=p0,relations=[[X[j],str(v)] for j,v in H.items()]))
    checks.append(dict(mode=mode,structural_pivots=count,pair_coefficient_rows=rows,secondary_zeros=kill));print(checks[-1],len(R),flush=True)
 f=p/('x'.join(map(str,S))+f'_m{len(R)}_Q_odd_LITA_E43-three-phase-cubic.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as z:
    def put(b):z.write(b);h.update(b)
    put(('FMMQ1 '+' '.join(map(str,(*S,len(R))))+'\n').encode())
    for w,V in R.values():
      U=[w.numerator,w.denominator]
      for Q in V:U.extend([len(Q),*(c for s in sorted(Q.items()) for c in s)])
      put((' '.join(map(str,U))+'\n').encode())
 out=dict(source=str(path),artifact=f.name,before=n0,rank=len(R),shape=S,checks=checks,sha256_uncompressed=h.hexdigest(),recipes=recipe)
 (p/(f.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='recipes'},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),[tuple(map(int,a.split(','))) for a in sys.argv[2:5]])
