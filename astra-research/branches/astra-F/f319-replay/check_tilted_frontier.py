from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import json,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f316-replay'))
from check_signed_DPS_atom_and_twirl import load,norm

def toy(L):
    lam=[Q(1,2),Q(1),Q(5,2)];B=Q(4,3);R,r=3,4
    assert sum(lam)==r and all(x>0 for x in lam)
    states={Q(1):1};checks=0;limit=[]
    for l in range(L):
        H=Q((l+2)**2)
        assert sum(m*h for h,m in states.items())==R**l
        N=sum(states.values());N_S=sum(m for h,m in states.items()if h>=H)
        tilted=sum((m*h/R**l)/h for h,m in states.items()if h>=H)
        assert tilted==Q(N_S,R**l)
        nxt=defaultdict(int)
        for h,m in states.items():
            assert h<=Q(15,8)*(l+2)**2
            if h>=H:nxt[h/B]+=r*m
            else:
                for a in lam:nxt[h*a/B]+=m
        assert Q(sum(nxt.values()),R**(l+1))-Q(N,R**l)==Q(r-R,R)*tilted
        assert Q(sum(nxt.values()),R**(l+1))<Q(4,3)
        states=nxt;checks+=len(states)
        if l+1 in (8,16,24,32):limit.append([l+1,len(states),str(Q(sum(states.values()),R**(l+1)))])
    return limit,checks

def sqrt_bound(q,d=10**14):
    lo=isqrt(q.numerator*d*d//q.denominator)
    u=Q(lo+1,d)
    assert Q(lo,d)**2<=q<u*u
    return u

def get_tables():
    T=load(); gg=Q(45,32)
    b=Q(58381,46080); bb=Q(44233,46080)
    M=[Counter(),Counter()]
    means=[Q()]*4
    for u,v,w in T:
        eu,ev=norm(u),norm(v)
        m1=m2=Q()
        for i,j in product(range(4),repeat=2):
            x=w[4*j+i]
            if not x:continue
            lam={Q(1,2):Q(1,2),Q(2):Q(1),Q(8):Q(2)}[eu*ev*x*x]
            p=sum(u[4*i+k]**2 for k in range(4))/eu
            q=sum(v[4*k+j]**2 for k in range(4))/ev
            d=Q(1) if p==q else (gg if p<q else 1/gg)
            vals=(lam*d*p,lam*d*(1-p)/3,lam*q/d,lam*(1-q)/d/3)
            for k,val in enumerate(vals):means[k]+=val/64
            m1=max(m1,lam*d);m2=max(m2,lam/d)
        M[0][m1]+=1;M[1][m2]+=1
    assert M[0]==M[1]==Counter({Q(45,32):16,Q(2):12,Q(1):8,Q(45,64):8,Q(32,45):4})
    assert means==[b,bb,b,bb]
    f_D=sum(v*sqrt_bound(a/b)for a,v in M[0].items())/48
    B_low=Q(141421356237309,10**14)*b
    assert Q(141421356237309,10**14)**2<2
    f_S=Q(4,3)*sqrt_bound(1/B_low)
    assert f_D<Q(999951,1000000) and f_S<Q(996098,1000000)
    h0=Q(1,2**20)
    cost_up=1+Q(1,3)*Q(2,2**10)/(1-f_S)
    assert cost_up<Q(6,5)
    return dict(means_div_sqrt2=list(map(str,means)),score_multiset_div_sqrt2={str(k):v for k,v in M[0].items()},
                fast_factor_upper=str(f_D),fallback_factor_upper=str(f_S),arithmetic_constant_upper=str(cost_up))

if __name__=='__main__':
    path,checks=toy(32)
    print(json.dumps(dict(status='PASS',threshold_toy_counts=path,toy_state_checks=checks,dps=get_tables()),indent=2))
