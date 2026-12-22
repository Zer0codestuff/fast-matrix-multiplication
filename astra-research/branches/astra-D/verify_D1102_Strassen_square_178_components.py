#!/usr/bin/env python3
"""Replay gauge transport and separating signatures of the 155/156 families."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from hashlib import sha256
import json
import numpy as np
from verify_D1067_DPS48_Kronecker_Strassen_full_tangent import standard
from scout_D1079_Strassen_squared_one_sided_component import make
from verify_D1083_Strassen_square_marked_mixed_components import gm,q,P,I
from verify_D1080_Strassen_square_two_components import mdet
from verify_D1094_Strassen_square_checkerboard_components import sample as sample155
from scout_D1097_Strassen_square_larger_checkerboard import sample as sample156,tangent,pair_proj
from scout_D1082_Strassen_square_mixed_disjoint_component import M

X,_=standard();X=X.reshape(7,3,2,2)
R=np.stack([X[:,a]@X[:,(a+1)%3]@X[:,(a+2)%3]for a in range(3)],axis=1)
def pure(t):return tuple(np.einsum('ij,kl,mn->ijklmn',*t).ravel())
D={pure(t):i for i,t in enumerate(X)}
assert len(D)==7
aut={}
for y in product([-1,0,1],repeat=4):
    a,b,c,d=y;dt=a*d-b*c
    if abs(dt)!=1:continue
    H=np.array(y).reshape(2,2)
    inv=np.array([d,-b,-c,a]).reshape(2,2)*dt
    assert np.array_equal(H@inv,I)
    V=tuple(D.get(pure(H@t@inv),-1)for t in X)
    if -1 not in V:
        assert sorted(V)==list(range(7)) and V[0]==0
        aut[V]=y
assert len(aut)==6
C=[tuple(D[pure(t[[i,(i+1)%3,(i+2)%3]])]for t in X)for i in range(3)]
assert all(sorted(c)==list(range(7)) and c[0]==0 for c in C)
A={(tuple(sorted(o[c[i]]for i in (0,1))),
    tuple(sorted(h[c[i]]for i in (0,1))))for o,h,c in product(aut,aut,C)}
B={(tuple(sorted(o[c[i]]for i in (0,1,3))),(h[c[1]],))
    for o,h,c in product(aut,aut,C)}
assert len(A)==36 and len(B)==54
assert len({r for r,c in B})==9 and len({c for r,c in B})==6

T={256*(4*i+j)+16*(4*j+k)+(4*k+i)for i,j,k in product(range(4),repeat=3)}
def checkBrentExact(gauges):
    Xq=np.vectorize(Q,otypes=[object])(X)
    Iq=np.vectorize(Q,otypes=[object])(I)
    U=np.repeat(Xq[None],7,axis=0);V=U.copy()
    for side,w,t,g in gauges:
        if isinstance(t,int):t=(t,)
        A=(V if side=='inner' else U)[w]
        if t==(0,):
            mat,inv=M(*g)
            A[:]=mat@A@inv
        else:
            if len(t)==1:G=[(a,R[t[0],a],h)for a,h in enumerate(g)]
            else:
                a,J=pair_proj(X,R,t)
                G=[(a,J,g)]
            for a,J,h in G:
                eq=Iq-J
                A[:,a]=(J+Q(h)*eq)@A[:,a]
                A[:,(a-1)%3]=A[:,(a-1)%3]@(J+Q(1,h)*eq)
        orig=np.array([Xq[i]for i in t])
        for i,E in zip(t,orig):
            ratios=[]
            for a in range(3):
                x=next(k for k in range(4)if E[a].flat[k])
                ratio=A[i,a].flat[x]/E[a].flat[x]
                assert ratio and np.array_equal(A[i,a],ratio*E[a])
                ratios.append(ratio)
            assert ratios[0]*ratios[1]*ratios[2]==1
            A[i]=E
    W=np.array([[np.kron(U[j,i,a],V[i,j,a])for a in range(3)]for i,j in product(range(7),repeat=2)],dtype=object)
    res=[Q(0)]*4096
    for A in W.reshape(49,3,16):
        for (i,u),(j,v),(k,w) in product(*(tuple((i,v)for i,v in enumerate(row)if v)for row in A)):
            res[256*i+16*j+k]+=u*v*w
    assert all(c==(i in T)for i,c in enumerate(res))
    return np.vectorize(lambda x:x.numerator*pow(x.denominator,-1,P)%P,otypes=[np.int64])(W)

def lo(D):return tuple(i for i,t in enumerate(D)if max(t)<=5)

Q0,U0,V0,G0,R0,C0,r0,c0=sample155(X,R,(0,1),(0,1),109441,False)
Q1,U1,V1,G1,R1,C1,r1,c1=sample156(X,R,(1,3),(0,),(0,1),109852)
assert np.array_equal(checkBrentExact(G0),Q0)
assert np.array_equal(checkBrentExact(G1),Q1)
assert (lo(R0),lo(C0))==((0,1),(0,1))
assert (lo(R1),lo(C1))==((0,1,3),(1,))
assert max(map(max,R1))<=6 and max(map(max,C1))==7
# Combinatorial universal row/column upper bounds by # exceptional products.
for r,c,rLow,cLow,mxa in [(r0,c0,(0,1),(0,1),6),(r1,c1,(0,1,3),(1,),6)]:
    r={a:((z,)if isinstance(z,int)else z)for a,z in r.items()}
    c={a:((z,)if isinstance(z,int)else z)for a,z in c.items()}
    RA={i:sum(i not in z for z in c.values())for i in range(7)}
    CA={j:sum(j not in z for z in r.values())for j in range(7)}
    assert all(RA[i]<=1 for i in rLow) and all(CA[j]<=1 for j in cLow)
    assert max(RA.values())<=mxa-4
    for i,j in product(r,c):
        assert (i in c[j]) or (j in r[i])
L=tangent(X,R,Q1,U1,V1,r1,c1);J=make(Q1)
assert not np.any(q(L@J))
a,b=mdet(L,P),mdet(J,P)
assert (a['order'],b['order'])==(156,2196)
cert155=Path('verify-D1098-Strassen-square-checkerboard-155-component.json').read_bytes()
assert sha256(cert155).hexdigest()=='934083346047ff56b7134abb81e4654781cffbca3dc794334665e028eeff55d9'
out=dict(prime=P,char0_exact_rational_checks=[4096,4096],
         base_gauges=[G0,G1],base_rank_signatures=[(R0,C0),(R1,C1)],
         family_minor156=a,Brent_minor2196=b,common_conjugation_certificates=[(h,g)for g,h in sorted(aut.items())],
         simultaneous_leg_cycles=C,signatures155=sorted(A),signatures156=sorted(B),
         ordered_components={'197':2,'170':14,'167':18,'156':2*len(B),'155':len(A)},total=34+2*len(B)+len(A))
s=json.dumps(out,separators=(',',':'))+'\n'
Path('verify-D1102-Strassen-square-178-components.json').write_text(s)
print('components',out['ordered_components'],'total',out['total'],'SHA',sha256(s.encode()).hexdigest())
