#!/usr/bin/env python3
"""Replay D851: dyadic designs, pinned tensor, genuine matrix-ring nested trace."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt, comb
from pathlib import Path
import hashlib, json
import numpy as np
from verify_D823_DPS48_stochastic_rounding_variance import load


def signwords(n):
    return product((-1,1), repeat=n)


def had(d):
    return np.array([[(-1)**((i&j).bit_count()) for j in range(d)] for i in range(d)], dtype=np.int64)


def traceprod(a,b):
    return int(np.sum(a*b.T))


def diagonal_system(d):
    # Every degree-four parity type: one fourth, two squares, or an odd exponent.
    axial=Q(2,d+2)
    patterns=((4,),(3,1),(2,2),(2,1,1),(1,1,1,1))
    for p in patterns:
        exact=axial*Q(len(p)==1,d)+(1-axial)*Q(all(j%2==0 for j in p),d*d)
        assert exact==Q({(4,):3,(2,2):1}.get(p,0),d*(d+2))
    DP=d-1; OP=comb(d,2); SY=DP+OP
    assert (1-Q(2,d+2))/d==Q(1,d+2)
    # e'=(trP*trQ+2 tr(PQ))/(d+2). The scalar trace subtractions
    # distribute the traceless coupling in exact dimension proportions.
    for pq, tp in [(0,1),(1,1),(-7,13),(19,-4)]:
        e=Q(tp+2*pq,d+2); z=pq-Q(tp,d)
        assert (e-Q(tp,d))/DP==(pq-e)/OP==z/SY
    return dict(d=d,axis_probability=str(axial),quartic_parity_types=len(patterns),traceless_dimension=SY)


def exhaustive_O4():
    # Raw literal S=P M, no projection decomposition in computation.
    p=np.array([[3,2,-1,4],[2,5,7,-2],[-1,7,1,3],[4,-2,3,7]],np.int64)
    q=np.array([[8,7,4,0],[7,2,1,3],[4,1,-1,2],[0,3,2,5]],np.int64)
    x=np.array([[1,4,1,0],[4,5,3,4],[1,3,1,0],[0,4,0,9]],np.int64)
    y=np.array([[0,3,-2,2],[3,6,2,0],[-2,2,8,2],[2,0,2,1]],np.int64)
    matrices=[np.eye(4,dtype=np.int64)]+[had(4)*sign for sign in signwords(4)]
    T=[0,0];count=0
    for i,m in enumerate(matrices):
        p0=m@p@m.T; q0=m@q@m.T
        for perm in permutations(range(4)):
            pp=p0[np.ix_(perm,perm)];qq=q0[np.ix_(perm,perm)]
            for signs in signwords(4):
                z=np.outer(signs,signs)
                T[i!=0]+=traceprod(pp*z,x)*traceprod(qq*z,y);count+=1
    # H/2 introduces /4 in each transformed Gram.
    got=Q(T[0],3*384)+Q(2*T[1],3*16*384*16)
    tp,tq,tx,ty=map(lambda a:int(np.trace(a)),(p,q,x,y))
    want=Q(tp*tq*tx*ty,16)+(traceprod(p,q)-Q(tp*tq,4))*(traceprod(x,y)-Q(tx*ty,4))/9
    assert got==want
    return dict(orientations=count, exact_contraction=str(got))


def raw_tape():
    raw=load()
    F=[np.array([np.array(f).reshape(4,4) for f in leg],dtype=object) for leg in zip(*raw)]
    U,V,W=F
    phi=sum(np.sum(a*a)*np.sum(b*b)*np.sum(c*c) for a,b,c in zip(U,V,W))
    psi=sum(np.sum((a@b)**2)*np.sum(c*c) for a,b,c in zip(U,V,W))
    assert (phi,psi)==(512,192) and len(U)==48
    # The pinned loader stores W cyclically as (column,row); actual output transposes it.
    W=W.transpose(0,2,1);F[2]=W
    for i,k,l,j,r,t in product(range(4),repeat=6):
        assert np.dot(np.multiply(U[:,i,k],V[:,l,j]),W[:,r,t])==int(k==l and i==r and j==t)
    return F, phi,psi


def nested_trace(F, n=16, s=4):
    # Random deterministic fixture; carry integer matrices with a common scale
    # at each level and take tr / s only at leaves. No finite precision used.
    rng=np.random.default_rng(413851)
    X=rng.integers(-2,3,size=(n,n),dtype=np.int64)
    Y=rng.integers(-2,3,size=(n,n),dtype=np.int64)
    I=np.eye(s,dtype=np.int64)
    A=X[:,:,None,None]*I
    B=Y[:,:,None,None]*I
    scales=[max(v.denominator for v in x.flat) for x in F]
    integer_tapes=[]
    for a,d in zip(F,scales):
        assert all((v*d).denominator==1 for v in a.flat)
        integer_tapes.append((a*d).astype(np.int64))
    U,V,W=integer_tapes
    H=had(4*s); D=isqrt(4*s)
    n_input_mul=0;badcomm=0;maxabs=0
    def recur(a,b,depth):
        nonlocal n_input_mul,badcomm,maxabs
        if depth==0:
            n_input_mul+=s*s
            badcomm+=bool(np.any(a[0,0]@b[0,0]!=b[0,0]@a[0,0]))
            r=traceprod(a[0,0],b[0,0]);maxabs=max(maxabs,abs(r))
            return np.array([[r]],dtype=np.int64)
        m=a.shape[0]//4
        S=(H*rng.choice([-1,1],(1,4*s)))[rng.permutation(4*s),:]
        S=S*rng.choice([-1,1],(4*s,1))
        assert np.array_equal(S@S.T,(D*D)*np.eye(4*s,dtype=np.int64))
        sr=rng.permutation(4);sc=rng.permutation(4)
        dr=rng.choice([-1,1],4);dc=rng.choice([-1,1],4)
        out=np.zeros((4,m,4,m),dtype=np.int64)
        a=a.reshape(4,m,4,m,s,s).transpose(1,3,0,4,2,5).reshape(m,m,4*s,4*s)
        b=b.reshape(4,m,4,m,s,s).transpose(1,3,0,4,2,5).reshape(m,m,4*s,4*s)
        a=(a@S.T).reshape(m,m,4,s,4,s).transpose(2,4,0,1,3,5)
        b=(S@b).reshape(m,m,4,s,4,s).transpose(2,4,0,1,3,5)
        a=a[sr]*dr[:,None,None,None,None,None]
        b=b[:,sc]*dc[None,:,None,None,None,None]
        pa=np.einsum('tij,ijabxy->tabxy',U,a)
        pb=np.einsum('tij,ijabxy->tabxy',V,b)
        ps=np.array([recur(x,y,depth-1) for x,y in zip(pa,pb)])
        p=np.einsum('tij,tab->iajb',W,ps)
        for i,j in product(range(4),repeat=2):
            out[sr[i],:,sc[j],:]=p[i,:,j,:]*dr[i]*dc[j]
        return out.reshape(4*m,4*m)
    Z=recur(A,B,2)
    den=s*(scales[0]*scales[1]*scales[2]*D**2)**2
    assert n_input_mul==s*s*48**2 and badcomm>0
    assert max(maxabs,int(np.max(abs(Z)))) < 2**53
    assert np.array_equal(Z,(X@Y)*den)
    return dict(n=n,s=s,depth=2,scalar_product_slots=n_input_mul,
                genuinely_noncommuting_leaf_inputs=badcomm,exact_output_coefficients=n*n,common_integer_scale=den)


def main():
    F,phi,psi=raw_tape()
    D=[diagonal_system(d) for d in (4,16,64,256,1024)]
    for d in (4,16,64,256):
        H=had(d)
        assert np.array_equal(H@H.T,d*np.eye(d,dtype=np.int64))
    caps=[]
    for s in (1,4,16,64,256,1024):
        ds=Q((4*s-1)*(4*s+2),2)
        f=lambda t: phi/Q(4**4)+(psi-phi/4)*(t-Q(1,4))/(16*ds)
        assert f(s)==2+Q(1,2*s+1) and f(0)==2-1/ds
        assert ds>=8*s*s
        # Coarse rational replays of the two analytic asymptotic constants.
        assert (f(s)/2)**s<=Q(4,3)
        assert (f(0)/2)**s>=Q(15,16)
        caps.append(dict(s=s,lower=str(f(0)),upper=str(f(s)),compressed_leaf_orbit=int(s*s),normalized_flatten_leaf_variance_bounds=[str(Q(1,s*s+2)),str(Q(3,s*s+2))]))
    out=dict(Brent_coefficients=4**6,Phi=str(phi),Psi=str(psi),
             central_quartic_designs=D,literal_twirl_O4=exhaustive_O4(),
             trace_fixture=nested_trace(F),macro_and_leaf_caps=caps)
    data=json.dumps(out,indent=2)+'\n'
    Path('verify-D851-embedded-trace-variance.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
