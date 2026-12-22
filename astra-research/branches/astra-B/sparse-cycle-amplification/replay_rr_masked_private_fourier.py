"""Finite cyclotomic DFT replay for both private input transforms over Z/35."""
from itertools import product
from random import Random
from pathlib import Path
import json
from replay_fixed_binary_packing_descent import BinaryField
HERE=Path(__file__).parent

def run(p):
    M=35;rng=Random(513092+p)
    if p==2:
        Q=16;F=BinaryField(4,0x13)
        add=lambda a,b:a^b
        neg=lambda a:a
        mul=F.mul
        power=F.pow
        V={0,1,2,3}
        h=lambda v:mul(1,2) if v==3 else 0
        exp=4
        def Zadd(a,b):return ((a[0]+b[0])%M,)
        def Zmul(a,b):return (a[0]*b[0]%M,)
        ZONE=(1,);ZZERO=(0,)
        ZZ=[(1,),(M-1,)]
    else:
        Q=9;exp=2
        add=lambda a,b:((a+b)%3)+3*((a//3+b//3)%3)
        neg=lambda a:(-a)%3+3*((-(a//3))%3)
        mul=lambda a,b:(((a%3)*(b%3)-(a//3)*(b//3))%3+
                         3*(((a%3)*(b//3)+(a//3)*(b%3))%3))
        def power(a,e):
            z=1
            while e:
                if e&1:z=mul(z,a)
                a=mul(a,a);e//=2
            return z
        V={0,1,2};h=lambda v:mul(v,v)  # -v^2/2=v^2 in ternary labels
        def Zadd(a,b):return ((a[0]+b[0])%M,(a[1]+b[1])%M)
        def Zmul(a,b):
            return ((a[0]*b[0]-a[1]*b[1])%M,
                    (a[0]*b[1]+a[1]*b[0]-a[1]*b[1])%M)
        ZONE=(1,0);ZZERO=(0,0)
        ZZ=[ZONE,(0,1),(M-1,M-1)]
    def Zs(a,b):return tuple((a*x)%M for x in b)
    def Zu(vs):
        v=ZZERO
        for a in vs:v=Zadd(v,a)
        return v
    def trace(a):
        s=0
        for j in range(exp):s=add(s,power(a,p**j))
        assert s<p
        return s
    def chi(a):return ZZ[trace(a)]
    def sub(a,b):return add(a,neg(b))
    def inv(a):return power(a,Q-2)
    ZinvQ=pow(Q,-1,M)
    allA=[[[rng.randrange(M)for _ in range(Q)]for j in range(3)]for a in range(Q)]
    allB=[[[rng.randrange(M)for _ in range(Q)]for j in range(3)]for a in range(Q)]
    def TF(f):return [Zu(Zs(f[b],chi(neg(mul(ω,b)))) for b in range(Q))for ω in range(Q)]
    def ITF(f):return [Zs(ZinvQ,Zu(Zmul(f[ω],chi(mul(ω,b))) for ω in range(Q)))for b in range(Q)]
    H_A=[[TF(f)for f in lanes]for lanes in allA]
    H_B=[[TF(f)for f in lanes]for lanes in allB]
    assert all(ITF(H_A[a][j])==[Zs(b,ZONE)for b in allA[a][j]]for a in range(Q)for j in range(3))
    checks=0
    V=sorted(V)
    # List distinct character restrictions; these are the tiny FFT lookup indices.
    characters=sorted({tuple(chi(mul(γ,v))for v in V)for γ in range(Q)})
    assert len(characters)==len(V)
    for _ in range(64):
        s=rng.randrange(1,Q);a0=rng.randrange(Q);x0=rng.randrange(Q);e=rng.choice(V)
        astar=add(a0,mul(s,e));xstar=add(x0,mul(inv(s),e))
        coeffA={v:[rng.choice([0,0,1,2,6,9,13])for _ in range(3)]for v in V}
        coeffB={v:[rng.choice([0,0,1,2,6,9,13])for _ in range(3)]for v in V}
        leadB=add(mul(a0,x0),mul(mul(a0,inv(s)),e))
        hE=lambda v:sub(add(mul(add(v,e),add(v,e)),h(add(v,e))),mul(e,v))
        ZA=[];ZB=[]
        for ω in range(Q):
            ua=[];ub=[]
            for v in V:
                A=Zu(Zs(coeffA[v][l],H_A[add(a0,mul(s,v))][l][ω]) for l in range(3))
                B=Zu(Zs(coeffB[add(v,e)][l],H_B[add(xstar,mul(inv(s),v))][l][ω])for l in range(3))
                ua.append(Zmul(A,chi(mul(ω,h(v)))))
                ub.append(Zmul(B,chi(mul(ω,hE(v)))))
            TA={c:Zu(Zmul(t,v)for t,v in zip(c,ua))for c in characters}
            TB={c:Zu(Zmul(t,v)for t,v in zip(c,ub))for c in characters}
            aidx=tuple(chi(mul(neg(mul(ω,mul(s,x0))),v)) for v in V)
            bidx=tuple(chi(mul(mul(ω,mul(astar,inv(s))),v))for v in V)
            ZA.append(TA[aidx]);ZB.append(TB[bidx])
        VA,VB=ITF(ZA),ITF(ZB)
        for beta in range(Q):
            directA=directB=0
            for v in V:
                a=add(a0,mul(s,v));x=add(x0,mul(inv(s),v))
                b=add(sub(beta,mul(mul(s,x0),v)),h(v));y=add(mul(a,x),b)
                directA+=sum(c*d for c,d in zip(coeffA[v],[allA[a][l][b]for l in range(3)]))
                directB+=sum(c*d for c,d in zip(coeffB[v],[allB[x][l][y]for l in range(3)]))
                k=sub(v,e)
                y_alt=add(add(add(beta,leadB),mul(mul(astar,inv(s)),k)),hE(k))
                assert y==y_alt
            assert VA[beta]==Zs(directA,ZONE)
            assert VB[add(beta,leadB)]==Zs(directB,ZONE)
            checks+=2
    return dict(label_prime=p,label_order=Q,modulus=M,characters_on_V=len(V),A_B_linear_factor_checks=checks)
report=[run(p)for p in (2,3)]
print(report)
(HERE/'RR-MASKED-FAST-PRIVATE-LINEAR-STAGES-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
