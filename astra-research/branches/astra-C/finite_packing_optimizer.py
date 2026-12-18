"""Finite parameters using the C05 separator and C07 exact balanced stage.
Float search only. Selected certificates use rational log bounds, no float.
"""
from fractions import Fraction as F
from math import comb, log
from pathlib import Path
import json
from grouped_grid_audit import iroot

def params(c,d,j,mode):
    if mode=='pass_v1':
        W=(c+2)**(2*d)//(d+1); M=W; L=1; u=c**(2*d); q=W; j=1
    else:
        h=(d+1)//(c+2); M=comb(d,h)**2; L=(c+1)**(2*(d-h)); u=c**(2*d);q=iroot(M,j)
    Q=q**j;S=L*Q;beta=(2*q-1)**j; m=j*(q-1)
    C=((beta**3+M**3-1)//M**3)**2;R=(S//u)**2
    if mode=='pass_v1':K=3*(2*d+1)*(m+1)-2;H=3*(2*d*(m+1)+2*m)
    else:K=1+3*m;H=6*m
    return M,S,C,R,K,H

def search(c,d,j,p0,q0,mode,max_k=3500):
    M,S,C,R,K,H=params(c,d,j,mode)
    if R<2:return
    tau=p0/q0;ls,lr,lm,lc=map(log,(S,R,M,C)); lk,lh=(log(K),log(H)) if H else (0.,0.)
    lng=tau*lr-lc
    if lng<=0:return
    ell=1;best=None; el2=log(2)
    for k in range(1,max_k+1):
        ell+=(3*ell-1+c-2)//(c-1)
        lv=2*ls+k*lr; lr0=3*lm+k*lc+6*ls+6*d*log(2*ell-1)
        margin=tau*lv-lr0
        if margin<=0:continue
        if best and lv>=best[0]:break
        if H:
            lcst=el2+lh+log(2*k)+(2*k-1)*lk
            if margin>lcst:h=1
            else:
                lo=1;hi=max(2,int(lcst/margin)+1)
                while hi*margin<=lcst+log(hi):hi*=2
                while lo+1<hi:
                    md=(lo+hi)//2
                    if md*margin>lcst+log(md):hi=md
                    else:lo=md
                h=hi
        else:h=1
        score=h*lv
        if best is None or score<best[0]:best=(score,c,d,j,k,h,ell)
    return best

def art(m,n=26):
    t=(m-1)/(m+1); r=t; z=t*t; a=F(0)
    for k in range(n):a+=r/(2*k+1);r*=z
    return 2*a,2*(a+r/((2*n+1)*(1-z)))

l2=art(F(2))
def ln(n):
    assert n>=1
    e=n.bit_length()-1
    if n.bit_length()<=96:
        m=F(n,1<<e);lo,hi=art(m)
    else:
        z=n>>(e-95);scale=1<<95
        lo,_=art(F(z,scale));_,hi=art(F(z+1,scale))
    return lo+e*l2[0],hi+e*l2[1]

def check(best,p0,q0,mode):
    _,c,d,j,k,h,ell=best
    M,S,C,R,K,H=params(c,d,j,mode)
    Lv=2*ln(S)[0]+k*ln(R)[0]
    Lr=3*ln(M)[1]+k*ln(C)[1]+6*ln(S)[1]+6*d*ln(2*ell-1)[1]
    LT=ln(2*h*H*2*k)[1]+(2*k-1)*ln(K)[1] if H else 0
    margin=h*p0*Lv-q0*(h*Lr+LT)
    assert margin>0
    return dict(mode=mode,tau=f'{p0}/{q0}',c=c,d=d,axes=j,rounds=k,tensor_power=h,terminal_ell=ell,log2_V=best[0]/log(2),proved_log_margin_lower_bound_numerator_hex=hex(margin.numerator),proved_log_margin_lower_bound_denominator_hex=hex(margin.denominator),margin_approx=float(margin))

if __name__=='__main__':
    hits=[]
    for p0,q0 in [(5,2),(12,5),(23,10)]:
        for mode in ('pass_v1','c07_grouped_grid'):
            best=None
            for c in range(4,32):
                for d in sorted(set([c,2*c,4*c,c*c,2*c*c,4*c*c,min(c**3,12000)])):
                    for j in ([1] if mode=='pass_v1' else [1,2,3,4,6,8]):
                        b=search(c,d,j,p0,q0,mode)
                        if b and (best is None or b[0]<best[0]):best=b
            if best is not None:
                cert=check(best,p0,q0,mode);hits.append(cert)
                print(p0,q0,mode,cert['log2_V'],best[1:6],cert['margin_approx'],flush=True)
    f=Path(__file__).parent/'C-FMM-08-finite-parameter-audit.json'
    with f.open('x') as out:json.dump(hits,out,indent=2);out.write('\n')
