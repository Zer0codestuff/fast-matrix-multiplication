"""Exact mass and one-entry exposures for the mixed-precision accuracy theorem."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, json, runpy, sys
P=Path(__file__).resolve().parent
load=runpy.run_path(str(P.parent/'ultra4-leakage'/'replay.py'))['load']
def qr(x):return [Q(x).numerator,Q(x).denominator]
# ln 2 = 2 atanh(1/3). Deliberately use a one-sided rational sum.
LOG_LO=2*sum(Q(1,(2*k+1)*3**(2*k+1))for k in range(10))
LOG_HI=LOG_LO+Q(2,21*3**21)*Q(9,8)
assert Q(69314718,10**8)<LOG_LO<LOG_HI<Q(69314719,10**8)
def min_mass(p):
    # Strict rational lower bound on 16 ln 2 (4**p - 1) - 1.
    coarse=16*LOG_LO*(4**p-1)-1
    if p>9:return coarse
    # Refining the midpoint quadrature raises its sum by convexity.
    # This sharper μ_p bound is cheap for the small output thresholds.
    from functools import lru_cache
    return max(coarse,sharp_low(p))
from functools import lru_cache
@lru_cache(None)
def sharp_low(p):
    I=sum(Q(2,j) for j in range(2**p+1, 2**(p+1), 2))
    s=I/LOG_HI
    assert 0<s<1
    return (1+s)/(1-s)
def exp(T,shape):
    m,n,p=shape
    U,V,W=T;out=[Q(0)]*3;ia=[];ib=[]
    absu=[list(map(abs,u))for u in U];absv=[list(map(abs,v))for v in V];absw=[list(map(abs,w))for w in W]
    su=list(map(sum,absu));sv=list(map(sum,absv));sw=list(map(sum,absw))
    M=sum(a*b*c for a,b,c in zip(su,sv,sw));wmax=max(max(w)for w in absw)
    for k in range(p):
        for i in range(m):
            g=k*m+i
            ww=[w[g]for w in absw]
            for j in range(n):
                u0=i*n+j;v0=j*p+k
                a=sum(x[u0]*y*z for x,y,z in zip(absu,sv,ww)if z)
                b=sum(x*y[v0]*z for x,y,z in zip(su,absv,ww)if z)
                ia.append((a,(i,j,k)));ib.append((b,(i,j,k)))
    A,a=max(ia);B,b=max(ib)
    def bits(x):return next(p for p in range(2,64)if min_mass(p)>x)
    r=len(T[0]);bound=m*p-r//n
    return {'shape':list(shape),'products':r,'minimum_dirty_output_bound':bound,
            'total_factor_mass':qr(M),'max_row_side_one_entry_exposure':qr(A),'max_column_side_one_entry_exposure':qr(B),
            'row_exposure_at':list(a),'column_exposure_at':list(b),
            'certified_min_product_precision_row':bits(A),'certified_min_product_precision_column':bits(B),
            'certified_min_product_precision_global':bits(M)}
def main():
    D={nam:exp(t,s)for nam,t,s in load()}
    q={'log2_interval':list(map(qr,(LOG_LO,LOG_HI))), 'threshold_below_actual':{str(p):qr(min_mass(p))for p in (2,3,4,5,8,11,24,53)},'schemes':D}
    p=P/'exposures.json'
    if '--verify' in sys.argv:assert json.loads(p.read_text())==q
    else:p.write_text(json.dumps(q,indent=2)+'\n')
    print('binary16 amplification threshold >',float(min_mass(11)))
    for k,d in D.items():print(k,d['total_factor_mass'],d['max_row_side_one_entry_exposure'],d['max_column_side_one_entry_exposure'],[d[f'certified_min_product_precision_{f}']for f in ('row','column','global')])
if __name__=='__main__':main()
