from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import sys,json
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(B/'f316-replay'))
from check_signed_DPS_atom_and_twirl import load,norm

def b2(e):return Q(2**e)if e>=0 else Q(1,2**(-e))
def binade(x):
    assert x>0
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<b2(e):e-=1
    assert b2(e)<=x<b2(e+1)
    return e
def rn(x,p):
    if not x:return Q(0)
    if x<0:return -rn(-x,p)
    h=b2(binade(x)-p+1);y=x/h;k=int(y);d=y-k
    return (k+int(d>Q(1,2)or(d==Q(1,2)and k%2)))*h
def is_mid(x,p):
    if not x:return False
    x=abs(x); h=b2(binade(x)-p+1)
    f=x/h
    return f-int(f)==Q(1,2)
def midbelow(x,p,mod=2):
    e=binade(x)
    for j in (e,e-1,e-2,e-3):
        q=int(x/b2(j-p))
        q=min(q,2**(p+1)-1)
        if q*b2(j-p)>=x:q-=1
        q=q-(q-1)%mod
        if q>2**p:
            z=q*b2(j-p)
            assert z<x and is_mid(z,p)
            return z,q
    raise AssertionError('no protected midpoint')
def dot(u,v):return sum(x*y for x,y in zip(u,v))

def proportional():
    S=[Q(3,5),Q(7,3),Q(3),Q(11),-Q(1,7),Q(17,13),Q(4097,4095)]
    # q≡1 modulo all odd denominators (and 2) isolates the target against non-dyadic ratios.
    from math import prod
    den=2*prod(z.denominator for z in S)
    for p in (44,53,64):
        m,q=midbelow(Q(53,50),p,den)
        assert q%den==1 and all(not is_mid(z*m,p)for z in S)
        for e in range(-5,6):
            w=b2(e)
            assert is_mid(w*m,p)
            for x in (m,m-b2(-100),m+b2(-100)):
                assert rn(-w*x,p)==-w*rn(x,p)
    return len(S)*3

def dps():
    T=load(); sig=[]
    for u,v,w in T:
        f=next(a for a in u if a);g=next(b for b in v if b)
        sig.append(tuple([a/f for a in u]+[b/g for b in v]))
    assert len(set(sig))==48
    t=32;u,v,w=T[t];assert (norm(u),norm(v),norm(w))==(16,2,Q(1,2))
    ans=[]
    for p in (4,8,16,24,53):
        m,q=midbelow(Q(11,2),p)
        h=b2(binade(m)-p+1)
        # Exact perturbed rational input pair, then normalize B's target form product to m.
        found=None
        for b in range(1,80):
          A=[Q(127,512)*x+Q((i*i+3*b*i+b)%37-18,2**(20+b))for i,x in enumerate(u)]
          V=[Q(7,10)*x+Q((3*i*i+b*i+3)%59-29,2**(20+b))for i,x in enumerate(v)]
          BB=[x*m/(dot(u,A)*dot(v,V))for x in V]
          F=[dot(a,A)*dot(c,BB)for a,c,z in T]
          if norm(A)<1 and norm(BB)<1 and all(not is_mid(vv,p)for j,vv in enumerate(F)if j!=t):
            found=(A,BB,F);break
        assert found is not None
        A,BB,F=found
        for eb in range(p+25,p+110):
            eps=b2(-eb)
            minus=[rn(z*(1-eps),p)for z in F]
            plus=[rn(z*(1+eps),p)for z in F]
            if [i for i in range(48)if minus[i]!=plus[i]]==[t]:break
        else:raise AssertionError('could not isolate')
        assert plus[t]-minus[t]==h and norm(BB)*(1+eps)**2<1
        def err(vals,e):
            return [sum((y-p0*e)*z[j]for y,p0,(_,_,z) in zip(vals,F,T))for j in range(16)]
        errors=[err(minus,1-eps),err(plus,1+eps)]
        half_jump_squared=h*h*norm(w)/4
        assert max(map(norm,errors))>=Q(999,1000)**2*half_jump_squared
        ans.append(dict(p=p,midpoint=str(m),changed_products=1,exact_half_jump_squared_over_u_squared=str(half_jump_squared/b2(-2*p))))
    return ans
print(json.dumps(dict(status='PASS',proportional_no_ties=proportional(),DPS_exact_witnesses=dps()),indent=2))
