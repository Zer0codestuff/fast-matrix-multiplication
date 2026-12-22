#!/usr/bin/env python3
"""Independent exact regressions for the coupled vector-lift argument."""
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import hashlib,json
import numpy as np
from verify_D851_embedded_trace_variance import raw_tape,had,signwords

def sq(m):return np.sum(m*m)
def non_symmetric_twirl():
    M=np.array([[3,2,-1,4],[1,5,7,-2],[-1,-3,1,3],[6,-2,4,7]],np.int64)
    C=np.array([[1,4,2,0],[4,5,3,4],[-1,3,1,0],[0,-4,0,9]],np.int64)
    mats=[np.eye(4,dtype=np.int64)]+[had(4)*sign for sign in signwords(4)]
    T=[0,0];count=0
    for i,m in enumerate(mats):
        M0=m@M@m.T
        for perm in permutations(range(4)):
            MM=M0[np.ix_(perm,perm)]
            for signs in signwords(4):
                z=np.outer(signs,signs)
                T[i!=0]+=int(np.sum((MM*z)*C))**2;count+=1
    got=Q(T[0],3*384)+Q(2*T[1],3*16*384*16)
    def components(X):
        N=int(np.trace(X));S=(X+X.T)*2-N*np.eye(4,dtype=np.int64);K=(X-X.T)*2
        return N,Q(int(sq(S)),16),Q(int(sq(K)),16)
    m,a,b=components(M);c,x,y=components(C)
    want=Q(m*m*c*c,16)+a*x/9+b*y/6
    assert got==want
    return dict(orientations=count,exact_rational_nonsymmetric_gram=str(got))

def palette(F,s=4):
    U,V,W=F;d=4*s;eye=np.eye(s,dtype=np.int64)
    normals=[Q(0)]*3
    for u,v,w in zip(U,V,W):
        z=sq(w)
        for a,b in product(range(4),repeat=2):
            C=np.kron(np.outer(u[a],v[:,b]),eye)
            tr=np.trace(C);C0=(C+C.T)/2-tr*Q(1,d)*np.eye(d,dtype=np.int64);K=(C-C.T)/2
            normals[0]+=z*tr*tr;normals[1]+=z*sq(C0);normals[2]+=z*sq(K)
    assert normals==[192*s*s,304*s,160*s]
    return dict(s=s,candidate_test_matrices=48*16,squared_traces_and_traceless_sectors=list(map(str,normals)))

def partial_trace():
    # One physical radix and one residual digit of size four, plus vector length 4.
    rng=np.random.default_rng(128853);d,s,m=4,4,4
    A=rng.integers(-2,3,(d,m,d,m,s),dtype=np.int64)
    B=rng.integers(-2,3,(d,m,d,m,s),dtype=np.int64)
    energy=int(sq(A))*int(sq(B));D=d*s
    A0=A.transpose(0,1,3,2,4).reshape(d*m,m,D)
    B0=B.transpose(2,3,1,0,4).reshape(d*m,m,D)
    H=had(D)*rng.choice([-1,1],(1,D))
    assert np.array_equal(H@H.T,D*np.eye(D,dtype=np.int64))
    L=(A0@H.T).reshape(d*m,m,d,s)
    R=(B0@H.T).reshape(d*m,m,d,s)
    # Pinned rank-one physical coefficient pair, testing arbitrary M and both subset cases.
    u=np.array([2,-3,1,0],np.int64);v=np.array([1,-3,2,-1],np.int64)
    T=np.kron(np.outer(u,v),np.eye(s,dtype=np.int64))
    l=np.einsum('aqcs,c->aqs',L,u);r=np.einsum('bqcs,c->bqs',R,v)
    results=[]
    for contract in (False,True):
        sum_mx=0;sum_tr=0;count=0
        for i,j in product(range(d*m),repeat=2):
            if contract:
                mats=[((A0[i].T@B0[j]),int(np.sum(l[i]*r[j])))]
            else:
                mats=[(np.outer(A0[i,x],B0[j,y]),int(np.sum(l[i,x]*r[j,y]))) for x,y in product(range(m),repeat=2)]
            for M,z in mats:
                assert int(np.sum((H@M@H.T)*T))==z
                sum_mx+=int(sq(M));sum_tr+=int(np.trace(M))**2;count+=1
        if contract:
            explicit=np.einsum('aqd,bqd->ab',A0,B0)
        else:
            explicit=np.einsum('aqd,brd->aqbr',A0,B0)
        assert sum_mx<=energy and sum_tr==int(sq(explicit))<=energy
        results.append(dict(contract_residual_digit=contract,literal_contractions=count,
                            raw_matrix_energy=sum_mx,partial_trace_energy=sum_tr,marginal_norm_product=energy))
    return results

def exp_upper(t):
    return 1+t+t*t/2+(t**3/6)/(1-t/4)

def bounds():
    tab=[]
    for s in (1,4,16,64,256,1024,4096):
        dim=4*s;J=Q((dim-1)*(dim+2),2);K=Q(dim*(dim-1),2)
        a,b=2-1/J,4*s/J
        c=s*Q(1,32)*(304/J+160/K)
        d=Q(3,4)+s*Q(1,16)*(304*(Q(1,2)-Q(1,dim))/J-80/K)
        assert b>0 and c>0 and d>0 and c+d<=a+b
        x=2+Q(1,5*s*s)
        assert (x-a)*(x-d)-b*c<0
        p=16*s/(5*J)
        assert b+Q(3,4)*p==2*p
        assert p*19*s/J<=Q(19,20*s*s)
        assert Q(7,5)*19173<26843
        assert J>=8*s*s
        tab.append(dict(s=s,pure_matrix=[list(map(str,z))for z in ((a,b),(c,d))],
                        tested_PF_lower=str(x),universal_Lyapunov_weight=str(p)))
    assert Q(21,5)*exp_upper(Q(19,40))<Q(261,100)**2
    assert Q(28,5)*exp_upper(Q(19,40)+Q(1,1024))<Q(301,100)**2
    return tab

def main():
    F,φ,ψ=raw_tape()
    out=dict(Brent_coefficients=4096,full_matrix_twirl=non_symmetric_twirl(),dyad_palette=palette(F),
             future_digit_partial_trace=partial_trace(),exact_controls=bounds(),
             exact_linear_RMS_prefactor_cap='261/100',mixed_precision_RMS_prefactor_cap='301/100')
    data=json.dumps(out,indent=2)+'\n';Path('verify-D854-coupled-vector-lift.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
