"""Finite exact polarized offsets, type fibre counts, and systematic expectation."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import json
from replay_fixed_binary_packing_descent import BinaryField
HERE=Path(__file__).parent

def run():
    ell=4;Q=256;F=BinaryField(8,0x11d);mul=F.mul
    basis=(2,4,8,15)
    V=[0]*16
    for z in range(1,16):
        j=(z&-z).bit_length()-1
        V[z]=V[z^(1<<j)]^basis[j]
    assert len(set(V))==16 and V[-1]==1
    inv={v:z for z,v in enumerate(V)}
    # Four two-bit residue blocks. First (low) coordinates encode the basis.
    types=[0]*Q
    for a in range(Q):
        z=inv[a&15]
        types[a]=sum(((z>>j&1)|((a>>(j+4)&1)<<1))<<(2*j)for j in range(ell))
    assert len(set(types))==Q
    assert types[1]==0b01010101
    def gg(z):
        out=0
        for i,j in combinations:
            if z>>i&1 and z>>j&1:out^=mul(basis[i],basis[j])
        return out
    combinations=[(i,j)for i in range(ell)for j in range(i+1,ell)]
    G=[gg(z)for z in range(len(V))]
    shifts={}
    for l in range(1,16):
        lam=V[l];shift=set()
        for u in range(16):
            corr=0
            for j in range(ell):
                if (l&u)>>j&1:corr^=mul(basis[j],basis[j])
            assert G[u^l]^G[u]^G[l]==mul(V[u],lam)^corr
            shift.add(G[l]^mul(lam,lam)^corr)
        assert len(shift)==2**l.bit_count()
        shifts[l]=shift
        count=sum(1 for t in range(Q)if all(((t>>(2*j))&3)==0
                for j in range(ell)if l>>j&1))
        assert count==Q//(4**l.bit_count())

    # t=pi(1), s=s^-1=1. Good 16-position cosets and 3 lanes over M2(Z).
    rng=Random(657432)
    FF=BinaryField(2,0b111)
    def C(i,h):return FF.mul(i>>2,h)^(i&3)
    def zm(a,b):return tuple(sum(a[(i//2)*2+k]*b[(i%2)+2*k]for k in range(2))for i in range(4))
    def zs(c,a):return tuple(c*v for v in a)
    def za(*X):return tuple(sum(v)for v in zip(*X))
    def rand3():return [tuple(rng.randrange(-4,5)for _ in range(4))for h in range(3)]
    def verify():
        out=set();cross=0;bank={};dataA={};dataB={}
        done=set()
        for a0 in range(Q):
            if a0 in done:continue
            done.update(a0^v for v in V)
            x0=a0^1
            for beta in (0,1,16,197):
                A=[];B=[];rows=[];cols=[]
                for i,v in enumerate(V):
                    a,x=a0^v,x0^v
                    b=beta^mul(x0,v)^G[i]
                    y=mul(a,x)^b
                    assert types[x]^types[a]==types[1]
                    ro,co=(a,b),(x,y);rows.append(ro);cols.append(co)
                    assert (ro,co) not in out;out.add((ro,co))
                    if ro not in dataA:dataA[ro]=rand3()
                    if co not in dataB:dataB[co]=rand3()
                    A.append(dataA[ro]);B.append(dataB[co])
                for i,j in product(range(16),repeat=2):
                    if i==j:continue
                    a,b=rows[i];x,y=cols[j]
                    z=i^j
                    off=y^mul(a,x)^b
                    tt=types[x]^types[a]
                    assert off in shifts[z]
                    assert all(((tt>>(2*h))&3)==0 for h in range(ell)if z>>h&1)
                    cross+=1
                for i in range(16):
                    H={j:next((h for h in range(2)if C(i,h)==C(j,h)),None)for j in range(16)if i!=j}
                    L={j:h for j,h in H.items()if h is not None};L[i]=2
                    P={j:(h,1)for j,h in L.items()};P[i]=(2,-1)
                    g=[([j for j in range(16)if C(i,h)==C(j,h)],h)for h in range(2)]
                    z=zs(-1,zm(za(*(A[j][h]for j,h in L.items())),
                                za(*(zs(s,B[j][h])for j,(h,s) in P.items()))))
                    coef=defaultdict(int)
                    for Y,h in g:
                        z=za(z,zm(za(*(A[j][h]for j in Y)),za(*(B[j][h]for j in Y))))
                        for j,k in product(Y,repeat=2):coef[j,k,h,h]+=1
                    for (j,h),(k,(s,c)) in product(L.items(),P.items()):coef[j,k,h,s]-=c
                    for (j,k,h,s),cc in coef.items():
                        if j==k:assert cc==int(i==j and h==s)
                        elif cc:
                            assert cc in (-1,1)
                            key=(rows[j],cols[k],h,s);raw=zm(A[j][h],B[k][s])
                            if key in bank:assert bank[key]==raw
                            else:bank[key]=raw
                            z=za(z,zs(-cc,bank[key]))
                    assert z==za(*(zm(A[i][h],B[i][h])for h in range(3)))
        return len(out),cross,len(bank)
    assert zm((0,1,0,0),(0,0,1,0))!=zm((0,0,1,0),(0,1,0,0))
    M,R,K=verify()

    # Independent exhaustive conditional-expectation expression on d=2,n=6,s0=16.
    total=Fraction(0);nn=0
    for parity in product(range(4),repeat=4):
        E=Fraction(0)
        for z in range(1,4):
            h=sum((p&z).bit_count()&1 for p in parity)
            E+=Fraction(1,8**z.bit_count()*16**h)
        total+=E;nn+=1
    exp=(Fraction(9,8)**2-1)*Fraction(17,32)**4
    assert total/nn==exp
    return dict(binary_label_order=Q,d=ell,exact_polar_pairs=16*15,weighted_parity_generators=nn,
                exact_weighted_expectation=str(exp),physical_cross_tests=R,M2Z_outputs=M,literal_bank_terms=K)
report=run();print(report,flush=True)
(HERE/'RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
