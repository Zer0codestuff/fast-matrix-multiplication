"""Regauge the three C26 pencil patches to the common integral 5→4 identity."""
from collections import Counter
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json,sys,math
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import normalize,dense,add,write
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,C,eval_at,canonical
from lita_pencil4 import chart_mat

def asF(x):return F(int(x.numerator),int(x.denominator))

def run(path):
    ds,R=wire_read(path);m0,n,_=ds;d=n//2;assert m0==n-6
    nt=14;l,r=basis_pivots(nt,3);Z=E_labels(nt);J=[Joint([E_symbolic(Z[i],nt) for i in p],ax) for ax,p in [(0,l),(2,r)]];
    K0=[k for k in range(n) if k not in [d+2,d+3,d,2,3,0]];assert len(K0)==m0
    def vertex(j):return j if j<5 else 5 if j==d-1 else j+1
    def coord(j):u,v=divmod(j,d);return (u,vertex(v))
    @memo(None)
    def pcoef(a,T,u,v):
        x=co(0,1,T,u,v) if a==1 else J[a//2].linear(T,u,v)
        return asF(eval_at(x,d-6))
    def factor(a,T):
        X={};h=0
        for i,j in product(K0 if a==0 else range(n),K0 if a==2 else range(n)):
            T0,u,v=canonical(T,coord(i),coord(j));q=pcoef(a,T0,u,v)
            if q:X[h]=q
            h+=1
        return X
    X=json.loads((BASE/'C-FMM-33-integral-pencil.json').read_text());new=[];rows=[]
    for t,site in enumerate(X['sites']):
        L=[]
        for k in (14,16,15,23,0):
            T=('boundary',(site,),k);L.append([factor(a,T) for a in (2,0,1)])
        S=[[L[i][j] for i in ids] for j,ids in enumerate(([0,2],[0,1,2,4],[0,1,2,3]))];T=[]
        for (c,a,b) in X['new']:
            Y=[];z=F(1)
            for i,V in enumerate((c,a,b)):
                Q={}
                for j,p in enumerate(V):
                    if p:add(Q,S[i][j],p)
                b0,w=normalize(Q);assert w;Y.append(b0);z*=w
            T.append((z,Y[1],Y[2],Y[0]))
        U=R[-12+4*t:][:4];delta,V=chart_mat(None,U+[(-w,a,b,c) for w,a,b,c in T]);
        assert not any(v for slab in delta for line in slab for v in line),(path,site)
        new+=T;rows.append(dict(site=site,old_denominator=math.lcm(*(w[0].denominator for w in U)),new_denominator=math.lcm(*(w[0].denominator for w in T))))
    R=R[:-12]+new;out=BASE/f'{m0}x{n}x{n}_m{len(R)}_C22_integral-pencils_Q.txt.gz';
    if not out.exists():write(out,ds,R)
    log=dict(n=n,source=path.name,output=out.name,rank=len(R),patches=rows,common_denominator=math.lcm(*(z[0].denominator for z in R)))
    (BASE/f'C-FMM-33-integral-pencils-n{n}.json').write_text(json.dumps(log,indent=2)+'\n');print(log,flush=True)

if __name__=='__main__':
    for name in sys.argv[1:]:run(Path(name))
