"""Exact Q checks of uniform cross-moment shape and scoped commutator bounds."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json
from flint import fmpq_mat,nmod_mat
PR=65521

def mat(rows):return fmpq_mat(rows)
def eye(n):return mat([[int(i==j)for j in range(n)]for i in range(n)])
def dg(x):return mat([[a*int(i==j)for j in range(len(x))]for i,a in enumerate(x)])
def cv(x):return mat([[a]for a in x])
def Fr(k):
    return int(k.numerator),int(k.denominator)
def prove_case(l,p):
    I=eye(l);one=cv([1]*l);J=one*one.transpose();P=I-J/l
    lam=l-1+p;c=2*(l-1)+p;a=c-2;b=c+2;aa=c+2*(l-1)
    XP=c*I+2*(J-I);XM=c*I-2*(J-I)
    assert XP==a*P+aa*J/l and XM==b*P+p*J/l
    if not p:
        R=cv([1]*(l-2)+[2,-l]);TT=dg([1]*(l-2)+[2,-l]);C=P*TT*P
        YP=(l-4)*TT+R*one.transpose()+one*R.transpose();YM=l*C
        H=l*TT-R*one.transpose()+one*R.transpose();assert H*one==mat([[0]]*l)
        K=P*(YP*XP.inv()*H-H*P*YM/b)*P
        CK=-(l*C*C)/(l-2)+((l-2)*R*R.transpose())/(l-1)
        # Flint's Q matrices accept signed integer division; keep rationals
        # on the right so checks don't depend on Python's reflected coercion.
        assert K==CK
        assert C.rank()==l-1 and K.rank()==l-1
        rs=F((l-2)*(2*l+1),2*l);rt=F(4*l**3-7*l*l+4,4*l*l)
        assert rt/rs**2-F(l*l-3*l+3,l*(l-2)**2)==F((l-3)*(l+1)**2,l*(l-2)**2*(2*l+1)**2)
        return dict(l=l,p=p,projection_rank=K.rank(),concise_dim=2*l-1,commutator_lower=2*l-2,rank_lower=3*l-2)
    r=[1]*(l-1)+[-(l-1)];R=cv(r);T=dg(r);Fm=R*one.transpose()+one*R.transpose()-2*T
    YP=(lam-1)*T+Fm;YM=(lam-1)*T-Fm
    KK=XM*YP-YM*XP
    X=2*one*R.transpose()+(2*l-2)*R*one.transpose()-2*l*T
    assert KK==2*X and X.rank()==l-1
    return dict(l=l,p=p,projection_rank=X.rank(),concise_dim=2*l,commutator_lower=2*l-2,rank_lower=3*l-1)

def scout(l,p):
    from random import Random
    rr=Random(9027489+l*179+p)
    def S(q):
        a,b=q[:l],q[l:];A,B=sum(a),sum(b);c=l-1+p
        return nmod_mat([[(((c*a[i]+B-b[i]) if i==j else 0)if j<l else (a[i]+b[j-l] if i!=j-l else 0))if i<l else (((c*b[i-l]+A-a[i-l]) if i==j else 0)if j>=l else (a[j]+b[i-l]if j!=i-l else 0))for j in range(2*l)]for i in range(2*l)],PR)
    X=S([1]*(2*l));assert X.rank()==2*l;I=X.inv();best=0
    for it in range(12):
        y=[rr.randrange(PR)for _ in range(2*l)];z=[rr.randrange(PR)for _ in range(2*l)]
        Y=S(y)*I;Z=S(z)*I;rk=(Y*Z-Z*Y).rank()
        if rk>best:best=rk;r0=(y,z)
        if rk==2*l:break
    return dict(l=l,p=p,rank=best,slices=r0)
def run():
    U=[prove_case(l,p)for l in range(4,17)for p in (0,1,2,5,11)];T=[scout(l,p)for l in range(3,17)for p in (1,2,5,11)]
    J=dict(exact_Q=U,modular_scoped_extra=T,scope='uniform crown cross-star packet with p extra pure moments, not full masked tensor; p>0 symbolic rank≥3l−1, p=0 l>=4 rank≥3l−2')
    Path('B-E35-NESTED-CROSS-UNIFORM-COMMUTATOR.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k!='modular_scoped_extra' else [(e['l'],e['p'],e['rank'])for e in v]for k,v in J.items()},flush=True)
if __name__=='__main__':run()
