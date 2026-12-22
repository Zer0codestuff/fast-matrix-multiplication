#!/usr/bin/env python3
"""Certify a genuinely new exact component using common-leg overlap."""
from scout_D1110_Strassen_square_overlapping_gauges import *
from verify_D1080_Strassen_square_two_components import mdet
from sympy import Matrix
from fractions import Fraction as Z
from hashlib import sha256
R=(1,3);C=tuple(range(7))
S=(0,4,0,4,0,0,0,1,0,0,0,0,0,0)
seed=121202
def lift(H,z):
    Hq=[None]*3
    for g,u in blocks(z):
        W=[]
        for i,v in enumerate(Ls):
            if not u>>i&1:continue
            a,b=v
            W.append([-a*b,-b*b,a*a,a*b])
        h=[int(t) if 2*int(t)<P else int(t)-P for t in H[g[0]].ravel()]
        if W:
            A,V=Matrix(W).rref()
            for i,j in enumerate(V):
                h[j]=-sum(Z(A[i,k])*h[k]for k in range(4)if k not in V)
        A=np.array(list(map(Z,h)),dtype=object).reshape(2,2)
        assert np.array_equal(np.vectorize(lambda x:x.numerator*pow(x.denominator,-1,P)%P,otypes=[np.int64])(A),H[g[0]])
        assert A[0,0]*A[1,1]!=A[1,0]*A[0,1]
        for a in g:Hq[a]=A
    return Hq
def inv(V):
    a,b,c,d=V.ravel();dt=a*d-b*c
    return np.array([d/dt,-b/dt,-c/dt,a/dt],dtype=object).reshape(2,2)
def isolate(Y,h,f):
    fac=Z(1)
    for a in range(3):
        if not f>>a&1:continue
        x=next(k for k in range(4)if X[h,a].ravel()[k])
        u=Y[h,a].ravel()[x]/int(X[h,a].ravel()[x])
        assert u and np.array_equal(Y[h,a],u*X[h,a].astype(object))
        fac*=u;Y[h,a]=X[h,a].astype(object)
    if f==7:assert fac==1
    else:Y[h,next(a for a in range(3)if not f>>a&1)]*=fac
def main():
    qmod,L=gen(R,C,S,seed);J=make(qmod)
    assert not np.any(q(L@J))
    A,B=mdet(L,P),mdet(J,P)
    assert (A['order'],B['order'])==(163,2189)
    _,rf,cf=profile(R,C,S)
    rng=np.random.default_rng(seed)
    Xq=np.vectorize(Z,otypes=[object])(X)
    U=np.repeat(Xq[None],7,axis=0);V=U.copy()
    FF={(i,j):s for (i,j),s in zip(product(R,C),S)}
    gauges={}
    for axis,states,other,U0 in ((0,cf,R,U),(1,rf,C,V)):
        for t,z in states.items():
            H,K,B0=groups(z,rng);A0=lift(H,z);B0=list(map(inv,A0))
            gauges[str((axis,t))]=[[str(v)for v in T.ravel()]for T in A0]
            Y=np.stack([A0[a]@Xq[:,a]@B0[(a+1)%3]for a in range(3)],axis=1)
            for j in other:
                f=mask(FF[j,t]if not axis else FF[t,j],axis)
                if f:isolate(Y,j,f)
            U0[t]=Y
    Q=np.array([[np.kron(U[j,i,a],Xq[j,a])+np.kron(Xq[i,a],V[i,j,a])-np.kron(Xq[i,a],Xq[j,a])for a in range(3)]for i,j in product(range(7),repeat=2)],dtype=object)
    assert np.array_equal(qmod,np.vectorize(lambda x:Z(x).numerator*pow(Z(x).denominator,-1,P)%P,otypes=[np.int64])(Q))
    T={256*(4*i+j)+16*(4*j+k)+(4*k+i)for i,j,k in product(range(4),repeat=3)}
    res=[Z(0)]*4096
    for A0 in Q.reshape(49,3,16):
        for (i,u),(j,v),(k,w) in product(*(tuple((i,v)for i,v in enumerate(row)if v)for row in A0)):
            res[256*i+16*j+k]+=u*v*w
    assert all(c==(i in T)for i,c in enumerate(res))
    Y=qmod.reshape(7,7,3,16)
    rows=[[gm(Y[i,:,a])for a in range(3)]for i in range(7)]
    cols=[[gm(Y[:,j,a])for a in range(3)]for j in range(7)]
    M=[]
    for (i,j),s in FF.items():
        if s<2:continue
        a=s-2
        for b in range(3):
            if b!=a:
                assert np.array_equal(U[j,i,b],Xq[i,b]) and np.array_equal(V[i,j,b],Xq[j,b])
        if np.array_equal(U[j,i,a],Xq[i,a]) or np.array_equal(V[i,j,a],Xq[j,a]):continue
        H=Q[7*i+j,a].reshape(2,2,2,2).transpose(0,2,1,3).reshape(4,4)
        rank=Matrix([[Z(v)for v in u]for u in H]).rank()
        M.append((i,j,a,rank))
    assert M and any(rank>=2 for i,j,a,rank in M)
    # All unexceptional legs in the two-overlap row/columns use the
    # complementary five one-digit matrices, which are exactly rank three.
    assert Matrix(X[[0,2,4,5,6],2].reshape(5,4).tolist()).rank()==3
    assert {i for i,row in enumerate(rows) if max(row)<=5}=={1,3}
    assert {j for j,col in enumerate(cols) if max(col)<=5}=={0,1,3}
    assert max(map(max,rows))==7 and max(map(max,cols))<=6
    D=json.loads(Path('verify-D1102-Strassen-square-178-components.json').read_text())
    Auts=[p for _,p in D['common_conjugation_certificates']]
    Cyc=D['simultaneous_leg_cycles']
    orbit={(tuple(sorted(a[c[j]]for j in (1,3))),
            tuple(sorted(b[c[j]]for j in (0,1,3))))for a,b,c in product(Auts,Auts,Cyc)}
    assert len(orbit)==27
    S0=dict(r=R,c=C,pattern=S,seed=seed,full_Brent_exact=4096,
            G=gauges,rows=rows,cols=cols,genuine_overlap_reshaped_ranks=M,
            prime=P,parameter_minor=A,jacobian_minor=B,ordered_signature_samples=sorted(orbit),mirror=True,total_new_163=54)
    s=json.dumps(S0,separators=(',',':'))+'\n'
    Path('verify-D1113-Strassen-square-overlapping-163-component.json').write_text(s)
    print(sha256(s.encode()).hexdigest(),M,rows,cols,'new components',2*len(orbit))
if __name__=='__main__':main()
