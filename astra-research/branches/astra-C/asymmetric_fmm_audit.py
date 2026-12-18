"""Finite certificates for C10; exact fractions for all certified margins."""
from itertools import product
from math import comb, log, sqrt
from pathlib import Path
import json
from grouped_grid_audit import iroot
from finite_packing_optimizer import ln

def params(c,d,j,kappa):
    h=(d+1)//(c+2); M=comb(d,h)**2; L=(c+1)**(2*(d-h)); u=c**(2*d)
    q=iroot(M,j); t=kappa*q; e=j*(t-1)//2
    G=sum((-1)**i*comb(j,i)*comb(e-i*t+j-1,j-1) for i in range(e//t+1))
    assert G>=1; J=L*G;beta=(q+t-1)**j
    Gamma=(beta**3+M**3-1)//M**3;R=(J//u)**2
    return M,J,G,q,Gamma,R

def opt(tau):
    best=None
    for c in range(3,29):
        x=1/c;lam=1+2*x+x*x/2+x*sqrt(4+8*x+x*x)/2
        for d in sorted(set([c*c,2*c*c,4*c*c,8*c*c,c**3,2*c**3,min(4*c**3,24000)])):
            for j,kappa in product([2,4,6,8,12,16,24,32],[1,2,3,4]):
                M,J,G,q,Gamma,R=params(c,d,j,kappa)
                if R<2:continue
                lj,lr,lm,lg=map(log,(J,R,M,Gamma));s=tau*lr-2*lg
                if s<=6*d*log(lam):continue
                a=b=1
                for k in range(1,3701):
                    V=2*lj+k*lr
                    if best and V>=best[0]:break
                    b+=(a+2*b-2+c)//c
                    a+=(b+2*a-2+c)//c
                    if k*s+(2*tau-6)*lj-3*lm-6*d*log(a+b-1)>0:
                        best=(V,c,d,j,kappa,k,a,b);break
    return best

def cert(z,p,q0):
    V,c,d,j,kappa,k,a,b=z
    M,J,G,q,Gamma,R=params(c,d,j,kappa)
    left=p*(2*ln(J)[0]+k*ln(R)[0]);right=q0*(3*ln(M)[1]+2*k*ln(Gamma)[1]+6*ln(J)[1]+6*d*ln(a+b-1)[1]);gap=left-right
    assert gap>0
    return dict(tau=f'{p}/{q0}',c=c,d=d,axes=j,right_multiple=kappa,rounds=k, log2_V=V/log(2), log2_G=log(G,2), log2_q=log(q,2), margin=float(gap), margin_bound_num_hex=hex(gap.numerator),margin_bound_den_hex=hex(gap.denominator))

if __name__=='__main__':
    data=[]
    for p,q in [(5,2),(12,5),(23,10)]:
        z=opt(p/q)
        if z:
            r=cert(z,p,q);data.append(r)
            print(p,q,{k:v for k,v in r.items() if not k.endswith('_hex')},flush=True)
    with (Path(__file__).parent/'C-FMM-10-audit.json').open('x') as out:json.dump(data,out,indent=2);out.write('\n')
