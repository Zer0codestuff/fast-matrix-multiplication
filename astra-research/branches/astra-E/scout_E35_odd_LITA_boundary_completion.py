"""Transfer exact oblique coordinate completion to the now-extended odd-LITA source."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from time import perf_counter
from math import gcd
import os,sys,json
from five_cut_transport import HERE,ROOT,construct
B=HERE.parent/'astra-B';sys.path.append(str(B))
from e12_circuit import Tape
from complete_fmm_crop import complete
from specialize_fmm_crop import cropped


def tape(n,adapt=True):
    start=perf_counter();U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True)
    def guard(k):assert k>=9 and k%2
    U._check_dimension=guard
    if adapt:
        p,q=construct.odd_basis(n);P=[[(j,int(v)) for j,v in enumerate(r) if v] for r in p];Q=[[(j,int(v)) for j,v in enumerate(r) if v] for r in q]
    y=[Tape(n*n) for _ in range(3)];O=[[],[],[]];W=[];s=n//2-2
    @memo(32768)
    def encode(j,G):
        def make(R):
            if not R:return y[j].zero
            if len(R)==1:
                i,v=R[0];return v*y[j].atom(i)
            h=len(R)//2
            return make(R[:h])+make(R[h:])
        return make(G).x
    for E in U.iter_terms(n):
        w=F(1,s**3) if adapt else F(1)
        for j,(T,h) in enumerate(E):
            if adapt:
                X=defaultdict(int)
                for i,z in T.items():
                    a,b=divmod(i,n)
                    for (u,p0),(v,q0) in product(P[a],Q[b]):X[u*n+v]+=z*p0*q0
                T={i:v for i,v in X.items() if v}
            c=gcd(*T.values());assert c;w*=F(c,h);G=tuple((a,v//c) for a,v in sorted(T.items()) if v);u=encode(j,G);assert u;O[j].append(u)
        W.append(w)
    assert len(W)==U.lita_odd_rank(n)
    print('tape',n,'adapt',adapt,'terms',len(W),'linear sizes',[len(t.code)-t.n-1 for t in y],'seconds',round(perf_counter()-start,1),flush=True)
    return [n]*3,y,O,W,[False]*len(W),set()


def run(n,stage,cases):
    start=perf_counter();R=tape(n,stage=='adapted');D=n//2;ret=[]
    if not cases:
        cases=[(i,j,str(s),o) for i,j in [(0,1),(1,0),(0,D),(1,D+1),(D,0),(D+1,1),(D-1,0),(2*D-1,D),(2*D,0),(0,2*D)] for s,o in [(0,'sparse'),(1,'sparse')]]
    for i,j,v,o in cases:
        try:Z=complete(n//2,i,j,F(v),o,1,prepared=R)
        except (IndexError,AssertionError) as e:
            print('not applicable',i,j,v,o,str(e),flush=True);continue
        ret.append(Z);print('RESULT',i,j,v,o,Z.get('profile',{}).get('products'),Z.get('profile',{}).get('linear'),'seconds',round(perf_counter()-start,1),flush=True)
        (HERE/f'E35-odd-boundary-completion-n{n}-{stage}.json').write_text(json.dumps(ret,indent=2)+'\n')
if __name__=='__main__':
    N=int(sys.argv[1]);stage=sys.argv[2];cases=[]
    for q in sys.argv[3:]:
        i,j,v,o=q.split(',');cases.append((int(i),int(j),v,o))
    run(N,stage,cases)
