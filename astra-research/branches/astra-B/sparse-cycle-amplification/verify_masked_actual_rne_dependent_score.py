#!/usr/bin/env python3
"""Exact finite tests for dependent digital product phases and score identities."""
from fractions import Fraction as F
from collections import Counter
import itertools, json, math, random
from verify_masked_actual_rne_digital_torus import grid,p2,exponent,rn,Z,SLP

def poly_int(k,a,b): return (b**(k+1)-a**(k+1))/(k+1)
def moments(collar,n=9):
    h=F(1,2); a=h-collar; mass=1-4*collar/3
    mu=[]; score=[]
    for k in range(n):
        pos_flat=poly_int(k,0,a)
        pos_collar=(h*h*poly_int(k,a,h)-2*h*poly_int(k+1,a,h)+poly_int(k+2,a,h))/collar**2
        mu.append((1+(-1)**k)*(pos_flat+pos_collar)/mass)
        pos_s=2*(h*poly_int(k,a,h)-poly_int(k+1,a,h))/collar**2
        score.append((1-(-1)**k)*pos_s/mass)
    assert mu[0]==1 and score[0]==0
    assert all(score[k]==k*mu[k-1] for k in range(1,n))
    return mu,score,8/(collar*mass)
def scored_power(mu,score,v,u,k):
    total=F(0)
    for multi in itertools.product(range(k+1),repeat=len(v)):
        if sum(multi)!=k: continue
        r=F(math.factorial(k))
        for a,b in zip(u,multi):
            r*=F(a)**b/math.factorial(b)
        for i,z in enumerate(v):
            term=r*z*score[multi[i]]
            for j,m in enumerate(multi):
                if i!=j: term*=mu[m]
            total+=term
    return total

def run():
    rr=random.Random(27451); res=Counter()
    dec=SLP(3)
    wire=dec.sub(dec.add(0,dec.mul(2,1)),2)
    zero=dec.sub(dec.sub(dec.add(0,1),0),1)  # fixed nonzero rounding leftovers
    out=dec.add(wire,zero)
    delta=F(1,16); C_eff=[F(2,3),F(9,5)]
    for p in (8,12,16,24):
        u=p2(-p)
        for rep in range(512):
            def chart():
                return rr.choice((-1,1))*F(rr.randrange(2**(p-1),2**p),2**(p-1))
            x,y,z=chart(),chart(),chart()
            nominal=[3*x*y,5*x*z,x*(y+z)]
            actual=[x*rn(3*y,p),x*rn(5*z,p),x*rn(y+z,p)]
            if any(not t or not v or exponent(t)!=exponent(v) for t,v in zip(nominal,actual)):
                res['boundary_skips']+=1; continue
            prod=[rn(z,p) for z in actual]
            de,_=dec.eval(nominal,'exact')
            dp,pre=dec.eval(prod,'round',p)
            spe=[p2(exponent(k)+1) if k else Z for k in de[dec.n:]]
            if any(s and (not v or exponent(v)+1!=exponent(s)) for s,v in zip(spe,pre)):
                res['boundary_skips']+=1; continue
            S=[p2(exponent(k)+1) for k in actual]
            L=max(dec.grid_period(spe),2*max(S))
            Big=15*L
            K=[(prod[i]/u)%Big for i in range(2)]
            R=[(prod[i]-actual[i])/u for i in range(3)]
            f=[(b-a)/u for a,b in zip(nominal,actual)]
            Fcorr=f[2]-f[0]/3-f[1]/5
            measurement=R[0]/3+R[1]/5
            h=(K[0]/3+K[1]/5-measurement+Fcorr)%L
            assert h==(actual[2]/u)%L
            assert grid(h,S[2])%L==(prod[2]/u)%L
            assert grid(h,S[2])-h==R[2]
            invalid=[(prod[i]/u)%L for i in range(2)]
            res['uncleared_period_mutants']+=int((invalid[0]/3+invalid[1]/5-measurement+Fcorr)%L!=h)
            res['no_pregate_offset_mutants']+=int((K[0]/3+K[1]/5-measurement)%L!=h)
            vec=[k%L for k in K]+[grid(h,S[2])%L]
            w0=dec.eval(vec,'exact')[0][out]
            wr=dec.eval(vec,'grid',spaces=spe)[0][out]
            observed=(dp[out]-de[out])/u
            known=(wr-w0)+f[0]+2*f[1]-f[2]-R[2]+measurement
            assert observed==sum(c*z for c,z in zip(C_eff,R))+known
            res['complete']+=1
    for b in (F(1,16),F(1,8),F(1,5)):
        mu,scr,I=moments(b)
        if b==F(1,16): assert I==F(1536,11)
        for u,v in [((2,-3,1),(3,2,0)),((2,-3,1),(1,1,1)),((2,0,4),(2,-5,-1))]:
            assert sum(a*b for a,b in zip(u,v))==0
            for k in range(8):
                assert scored_power(mu,scr,v,u,k)==0
                res['exact_score_orthogonality_tests']+=1
            assert scored_power(mu,scr,(1,0,0),u,1)==2
            res['nonkernel_score_mutants']+=1
    res['constant_13_over_24_verified']=int(1-F(5,4)+F(19,24)==F(13,24))
    assert min(res['uncleared_period_mutants'],res['no_pregate_offset_mutants'])>100
    print(json.dumps(res,indent=2,sort_keys=True))

if __name__=='__main__': run()
