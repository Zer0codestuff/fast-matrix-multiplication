"""Full Q(m) orbit proof of three fixed and one marked E37 pair identities."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from time import perf_counter
from functools import lru_cache as memo
from math import prod
import sys,json
from E37_odd_shear_symbolic import value,z,o,coords,m,t
p=Path(__file__).resolve().parent
def run(path,sel):
 t0=perf_counter();D=[];Q=json.load(open(path));Q=[v for v in Q if v['relation'] in sel]
 @memo(None)
 def coeff(c):
    w=F(c);a=abs(w)
    T0={F(1):o,F(2):2*o,F(7):t/2,F(14):t,F(28):2*t,F(182):t*(t-1),F(91):t*(t-1)/2,F(196,53):t*t/(4*t-3)}
    return T0[a]*(1 if w>0 else -1)
 for R in Q:
    f=R['relation'];marked=R['mark_symbol'] if f==4 else None;fix={0,1,2,3,4,5}|({marked} if marked is not None else set());M=m-int(marked is not None);A=[((k,tuple(v),r),coeff(c)) for (k,v,r),c in R['coefficients']];H=defaultdict(lambda:z);cnt=Counter();mode={}
    @memo(8192)
    def orbit(g,V):
        x={};return tuple(j if j in fix else x.setdefault(j,8+len(x)) for j in g),len(x)
    @memo(None)
    def fp(x,n):return prod((x-j for j in range(n)),start=o)
    @memo(None)
    def fac(a,qi,b,sigma):
        return fp(M-b,a+qi-b)/(sigma*prod(6-a-j for j in range(qi)))
    @memo(18000)
    def form(axis,g):
        ans=[]
        for r,c in coords(axis,tuple(sorted(fix-{5}))+tuple(range(8,14))):
            a=value(axis,(r,c),g)
            if a:ans.append((r,c,a))
        return ans
    for ix,(g,x) in enumerate(A):
        k,v,r=g;W=set(v)-fix;a=len(W);assert a<=3
        sigma=sum(orbit(v[i:]+v[:i],0)[0]==v for i in range(3)) if k=='cube' else 1;assert sigma in (1,3)
        gv=g
        if k=='cube':
            order=lambda j: 99 if j==4 else 100 if j==5 else j
            vv=[v[i:]+v[:i] for i in range(3)];vv=[Q for Q in vv if order(Q[0])<order(Q[1])<order(Q[2]) or order(Q[0])>order(Q[1])>order(Q[2])];assert len(vv)==1,(g,vv)
            gv=k,vv[0],r
        B=form(1,gv);C=form(2,gv)
        for (u,v,y),(r,s,w) in product(B,C):
            b0=(u[1],v[1],r[1],s[1]);b1=(u[0],v[0],r[0],s[0]);Q,b=orbit(b0,0);qi=len(set(b0)-fix-W);assert 0<=a+qi-b
            key=(Q,b1);h=x*y*w*fac(a,qi,b,sigma);H[key]+=h;cnt['products']+=1
        if not (ix+1)%20:print('relation',f,'term',ix+1,'of',len(A),'rows',len(H),'elapsed',round(perf_counter()-t0,1),flush=True)
    bad=[(k,str(u)) for k,u in H.items() if u];ext=dict(relation=f,pivot=R['pivot'],marked=marked,orbits=len(A),rows=len(H),products=cnt['products'],mismatches=len(bad),first_error=bad[:4]);D.append(ext);print(ext,flush=True)
    (p/f'E37-odd-shear-uniform-pair-{f}.json').write_text(json.dumps(ext,indent=2)+'\n')
    assert not bad,(f,bad[:4])
if __name__=='__main__':run(Path(sys.argv[1]),set(map(int,sys.argv[2].split(','))))
