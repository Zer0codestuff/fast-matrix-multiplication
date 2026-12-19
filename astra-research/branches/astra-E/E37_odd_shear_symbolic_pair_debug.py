from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
from functools import lru_cache as memo
import json,gzip,sys
from merge_weighted_pairs_exact import load,read
from E37_odd_shear_symbolic import value,eval_at
from E37_odd_shear_specialize_raw_pairs import run
from E37_odd_shear_symbolic_pair_check import run as _run
def main():
 d=16;m=d-5;S=(31,32,33);p=Path('31x32x33_m14669_Q_odd_LITA_E37-shear.txt.gz')
 tags=[(k,tuple(v),r) for k,v,r in json.load(open(str(p).removesuffix('.txt.gz')+'-tags.json'))]
 with gzip.open(p,'rt')as f:load(f);T=[read(L) for L in f]
 R=json.load(open(str(p).removesuffix('.txt.gz')+'-E37-exact-pair-lifts-sparse.json'))[int(sys.argv[1])]
 def vtx(x):return x if x<4 else 4 if x==d-1 else 5 if x==d else x+2
 def coord(j,k):
    n,m=S[j],S[(j+1)%3];i,k=divmod(k,m)
    def slot(i,w):
        i+=int(w==2*d-1 and i>=d+3);r,q=divmod(i,d);return (0,5) if r==2 else (r,vtx(q))
    return slot(i,n),slot(k,m)
 def at(j,u,g):
    r=eval_at(value(j,coord(j,u),g),m);return F(int(r.numerator),int(r.denominator))
 def exact(j,k,tag,h):
    i,c=min(T[k][1][j],key=lambda q: abs(q[1]))
    a=at(j,i,tag)/c;u=at(j,h,tag);v=dict(T[k][1][j]).get(h,0)*a
    return a,u,v

 U=defaultdict(list);RR=json.load(open('E37-odd-shear-orient-raw-coeffs-d16.json'))[int(sys.argv[1])];print('ids',R['modular_support'],RR['relation'])
 def pat(g):
    h,V,k=g
    def C(V):
        X={};return tuple(j if j<6 else X.setdefault(j,8+len(X)) for j in V)
    return h,min(C(V[i:]+V[:i]) for i in range(3)) if h=='cube' else C(V),k
 a0=R['source_pivot'];k0,V,r=tags[a0];g=k0,tuple(map(vtx,V)),r
 b0=exact(1,a0,g,0)[0]*exact(2,a0,g,64)[0]
 for k,c in R['expanded']:
    k0,V,r=tags[k];g=k0,tuple(map(vtx,V)),r
    a,u,v=exact(1,k,g,0);b,x,y=exact(2,k,g,64)
    U[pat(g)].append(F(c)*u*x*b0/a/b)
 out=F(0);diff=F(0)
 for (h,V,k),c in RR['coefficients']:
    g=h,tuple(V),k;sigma=sum(pat((h,V[i:]+V[:i],k))[1]==tuple(V) for i in range(3)) if h=='cube' else 1
    # Compare exact number of source positions first: orbit size from concrete grouping.
    p=tuple(V);q=at(1,0,g)*at(2,64,g)*F(c)*len(U[g]);b=sum(U[g]);out+=q;diff+=b-q
    if b!=q:print(g,'count',len(U[g]),'exact shape count product',b,'from symbolic representative',q,'difference',b-q,'sigma naive',sigma)
 print('symbolic sum',out,'real sum',out+diff,'diff',diff)
if __name__=='__main__':main()
