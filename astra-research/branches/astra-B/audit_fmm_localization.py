"""Denominator localization for the integral-pencil C26/C27 and E20 circuits."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import math,json,sys
from sympy import QQ,Poly,symbols,sympify,fraction,cancel,factor_list
C=Path('../astra-C');E=Path('../astra-E');m=symbols('m')

def expr(v):return sympify(str(v),locals={'m':m})
def poly(P):return sum(expr(q)*m**i for i,q in P)
def read(p):return json.loads(Path(p).read_text())
def plan(p):
    def row(L):
        for _,n,d in L:yield poly(n)/poly(d)
    R=read(p)
    for q in R if isinstance(R,list) else [R]:
        q=q.get('plan',q)
        for k in ('global_rows','local_rows'):
            for r in q[k]:yield from row(r)
def certificate(p,k):
    R=read(p)
    for q in R if isinstance(R,list) else [R]:
        for _,x in q[k]:yield expr(x)

# Every code division in raw LITA basis, rho/C, synthetic border, H, edge,
# boundary, centre, and phase gauges uses a divisor in this generating list.
fundamental=[expr(s) for s in ('1/2','1/3','1/8','1/(m+4)','1/(2*(m+4))','1/(4*(m+4)**2)','1/(m+5)','1/(m+6)','1/(3*(m+5)**2)','1/(3*(m+6))','(m+5)/(m+6)','(m+6)/(m+5)')]
def core26():
    yield from fundamental
    yield from plan('C26-AFFINE-FILL-PLANS.json')
    for Q in read('C26-UPDATE-ORBITS.json')['maps']:
        for *_,v in Q:yield expr(v)
    for J in read('C26-SHIFT-TABLE-BUDGET.json')['degree2']:
        for *_,v in J['cover']:yield expr(v)
        for v in J['scale_cache']:yield expr(v)
def core27(axis):
    yield from core26()
    R=read('C27-SEVENTH-FILL-PLANS.json')[axis]['plan']
    for k in ('global_rows','local_rows'):
        for L in R[k]:
            for _,n,d in L:yield poly(n)/poly(d)
def e20():
    yield from fundamental
    yield from plan('E12-FILL-PLANS.json')
    yield from plan('E12-A2-FILL-PLAN.json')
    for r in read(E/'five-cut-symbolic-relations.json'):
        if 'relation' in r:
            for _,q in r['relation']:yield expr(q)
        else:yield expr(r['coeff'])
    for r in read('E12-SHIFTED-TABLE-BUDGET.json')['proof']:
        for *_,q in r['cover']:yield expr(q)
        for q in r['magnitude_signatures']:yield expr(q)
    for k in ('fixed-global-symbolic-relation-from-D.json','marked-symbolic-relations.json','dense-global-pivot-symbolic-relation.json'):
        yield from certificate(E/k,'relation')
    for r in read(E/'partial-a2-merge-certificate-e12.json')['steps']:yield expr(r['ratio'])
def denominfo(seq):
    D=Counter();L=1;N=0;good=set()
    for a in seq:
        v=cancel(a);num,den=fraction(v);pol=Poly(den,m,domain=QQ);N+=1
        z,F0=factor_list(pol);z=abs(z)
        assert z.q==1,(a,v,z)
        L=math.lcm(L,int(z))
        for t,n in F0:
            # Factor normalization chosen by SymPy is primitive integral (not necessarily monic).
            c=t.clear_denoms(convert=True)[1].primitive()[1]
            assert c.degree()==1 and abs(c.LC())==1,(a,v,t)
            D[str(c.as_expr())]=max(D[str(c.as_expr())],n)
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
        if L%p==0:continue
        F0=[Poly(expr(t),m,domain=QQ) for t in D]
        for j in range(p):
            if all(int(t.eval(j))%p for t in F0):good.add((p,(j+6)%p))
    P0=[];n2=L;d=2
    while d*d<=n2:
        if n2%d==0:
            P0.append(d)
            while n2%d==0:n2//=d
        d+=1
    if n2>1:P0.append(n2)
    return dict(expressions=N,integer_factor_lcm=L,integer_bad_primes=P0,linear_factors=dict(D),
      allowed_d_residues={p:[r for pp,r in sorted(good) if pp==p] for p in sorted({p for p,r in good})})
if __name__=='__main__':
    A={name:denominfo(F) for name,F in [('E20',e20()),('C26',core26()),('C27-homogeneous',core27(0)),('C27-mixed',core27(1))]}
    Path('FMM-CIRCUIT-LOCALIZATION.json').write_text(json.dumps(A,indent=2)+'\n')
    print({name:{k:v for k,v in x.items() if k!='allowed_d_residues'} for name,x in A.items()},flush=True)
