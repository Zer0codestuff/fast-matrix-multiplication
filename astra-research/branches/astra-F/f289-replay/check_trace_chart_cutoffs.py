"""Rational bounds for trace chart widths, bank margin and digit counts."""
from fractions import Fraction as F
import json

def log_range(x,K=24):
    z=(x-1)/(x+1)
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(K))
    hi=lo+2*z**(2*K+1)/((2*K+1)*(1-z*z))
    return lo,hi

def logbase(x,p):
    a,b=log_range(F(x)); c,d=log_range(F(p))
    return a/d,b/c

def numeric(p):
    if p==2:
        L=4000;b0=F(74,100);g=F(202,100);kappa=4;width=F(1,23000)
        taubase=F(32,17);lambase=F(5,4)
        want_eta=F(6134,10**8);want_loss=F(4820,10**8)
    else:
        L=30000;b0=F(43,10);g=F(303,100);kappa=6;width=F(1,30000)
        taubase=F(81,29);lambase=F(11,9)
        want_eta=F(5509,10**8);want_loss=F(4037,10**8)
    msize=b0/L
    gamma=F(26,100)
    tau0,tau1=logbase(taubase,p)
    lam0,lam1=logbase(lambase,p)
    eta_lo=msize*((1-gamma)*tau0-gamma*(1+lam1))
    eta_hi=msize*((1-gamma)*tau1-gamma*(1+lam0))
    assert eta_lo>want_eta
    theta=kappa*msize
    xi=(6*kappa*b0+3*g+1)/L
    loss=(theta+xi)**2/(1+theta)
    assert loss<want_loss<eta_lo
    assert width<F(94,100)*gamma*msize
    assert theta-width>loss
    assert 6*theta-width>loss
    return {'p':p,'d/m':float(gamma*msize),'width':float(width),
            'capacity':float(F(94,100)*gamma*msize),'eta_lo':float(eta_lo),
            'eta_hi':float(eta_hi),'loss_upper':float(loss)}

def digits(p,r):
    def enc(u):
        if p==3 and r==2:return(u>>1,u&1)
        return (u,)
    for d in range(p):
        ds={tuple((a-b)%r for a,b in zip(enc((u+d)%p),enc(u))) for u in range(p)}
        assert len(ds)<=1 if d==0 else len(ds)<=p

for p in (2,3):
    for r in (2,3,5,7,11,101):digits(p,r)
print(json.dumps({'status':'PASS','digit_instances':12,
                  'rational_cutoff_intervals':[numeric(2),numeric(3)]},indent=2))
