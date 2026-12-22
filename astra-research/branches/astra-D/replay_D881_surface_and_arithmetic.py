#!/usr/bin/env python3
"""Replay serialized exact bivariate fixed-U tape, relative tangents, and trace tests."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import hashlib,json,numpy as np
from flint import nmod_mat
from sympy import symbols, factor
from verify_D823_DPS48_stochastic_rounding_variance import load
from verify_D858_fixed_output_dps_tangent import ints

def sgnpoly(P,x,y):
    return sum(int(v)*x**a*y**b for (a,b),v in P.items())

def csum(X,Y):
    H=Counter()
    for (a,b),v in X.items():
        for (c,d),w in Y.items():
            H[a+c,b+d]+=v*w
    return {k:x for k,x in H.items() if x}

def mats(A):
    return A.reshape(48,3,4,4).transpose(1,0,2,3)

def rays(Z, side):
    rows=[]
    for M in Z:
        C=M.reshape(-1)
        p0=next(i for i,v in enumerate(C) if v)
        R=[]
        for i,j in product(range(4),repeat=2):
            E=np.zeros((4,4),np.int64);E[i,j]=1
            X=((E@M) if side==0 else (M@E)).reshape(-1)
            R.append(list(C[p0]*X-X[p0]*C))
        rows.extend(map(list,zip(*R)))
    p=1009
    return nmod_mat(len(rows),16,[int(v)%p for a in rows for v in a],p).rank()

def main():
    infile='verify-D881-DPS48-fixed-U-rational-surface.json'
    blob=Path(infile).read_bytes();z=json.loads(blob)
    ((U,du),(V,dv),(W,dw))=map(ints,zip(*load()));sc=du*dv*dw
    base=np.stack([U,V,W],axis=1)
    assert z['working_order']==[1,2,0]
    D={tuple(k):int(c) for k,c in z['denominator']}
    DH=csum(D,D)
    N={}
    for k,L in z['numerator']:
        X=np.zeros(1536,np.int64);seen=set()
        for a,b in L:
            assert a not in seen;seen.add(a);X[a]=int(b);assert int(X[a])==b
        N[tuple(k)]=X.reshape(48,2,16)
    assert D[0,0]==1
    assert np.array_equal(N[0,0],base[:,1:])
    flat=base[:,[1,2,0]]
    T=np.einsum('ti,tj,tk->ijk',flat[:,0],flat[:,1],flat[:,2])
    E=np.zeros((16,16,16),np.int64)
    for i,j,k in product(range(4),repeat=3):
        E[4*j+k,4*k+i,4*i+j]=sc
    assert np.array_equal(T,E)
    M=max(int(np.max(np.abs(X))) for X in N.values())
    A=int(np.max(np.abs(U)));nmax=len(N)**2*48*A*M**2+max(map(abs,DH.values()))*sc
    assert nmax<2**62
    out={}
    for (a,b),V0 in N.items():
        for (c,d),W0 in N.items():
            k=(a+c,b+d)
            if k not in out:out[k]=np.zeros_like(E)
            out[k]+=np.einsum('ti,tj,tk->ijk',V0[:,0],W0[:,1],U)
    for k in set(out)|set(DH):
        assert np.array_equal(out.get(k,np.zeros_like(E)),DH.get(k,0)*E)
    a0=json.loads(Path('verify-D878-DPS48-other-fixed-leg-tangents.json').read_text())[0]
    piv=a0['gauge_coords']
    for k,(i,j) in enumerate(((1,0),(0,1))):
        r=(N[i,j]-D.get((i,j),0)*N[0,0]).reshape(-1)
        expect=a0['exact_sparse_tangent_basis'][k]
        assert not any(r[t] for t in piv)
        s=[[k,int(v)]for k,v in enumerate(r)if v]
        assert s==expect
    assert rays(U.reshape(48,4,4),0)==rays(U.reshape(48,4,4),1)==15
    U1=[Z for Z in U.reshape(48,4,4) if nmod_mat(4,4,[int(v)%1009 for v in Z.flat],1009).rank()==1]
    assert len(U1)==32 and rays(U1,0)==rays(U1,1)==15
    assert all(not np.any(N.get(k,np.zeros_like(N[0,0])).reshape(-1)[piv]-D.get(k,0)*N[0,0].reshape(-1)[piv]) for k in set(N)|set(D))
    p=1009
    def evalmod(x,y):
        X=np.zeros((48,2,16),np.int64)
        d=sgnpoly(D,x,y)%p
        if not d:return None
        for (a,b),Z in N.items():X+=(pow(x,a,p)*pow(y,b,p)%p)*Z
        Z=base.copy()
        Z[:,1:]=(X*pow(d,-1,p))%p
        return np.einsum('aij,bjk,cki->abc',*mats(Z))%p
    def tr3(k0,k1,k2):
        vi={k:Z[k1,0].reshape(4,4)for k,Z in N.items() if Z[k1,0].any()}
        wi={k:Z[k2,1].reshape(4,4)for k,Z in N.items() if Z[k2,1].any()}
        R=Counter()
        for (a,b),X in vi.items():
            Y=U[k0].reshape(4,4)@X
            for (c,d),W0 in wi.items():
                R[a+c,b+d]+=int(np.einsum('ij,ji->',Y,W0))
        return {k:x for k,x in R.items() if x}
    known=evalmod(0,0);base_tr=np.einsum('aij,bjk,cki->abc',*mats(base))
    candidates=[]
    for i,j in combinations(range(48),2):
        for a in range(3):
            s=[i]*3;t=[j]*3;s[a]=j;t[a]=i
            s,t=tuple(s),tuple(t)
            q=Q(int(base_tr[s])*int(base_tr[t]),sc**2)
            if q.denominator!=1:candidates.append((s,t,q))
    old=len(candidates)
    for x,y in [(2,3),(3,2),(5,7),(9,17),(25,49),(77,211),(257,439)]:
        X=evalmod(x,y)
        if X is None:continue
        candidates=[(s,t,q) for s,t,q in candidates if (X[s]*X[t]-known[s]*known[t])%p==0]
    sure=[]
    D4=csum(DH,DH)
    for s,t,q in candidates:
        a,b=tr3(*s),tr3(*t)
        c=csum(a,b)
        if c=={k:q*sc**2*v for k,v in D4.items()}:
            sure.append([s,t,str(q)])
    x,y=symbols('x y')
    a=tr3(32,32,34);b=tr3(34,34,32)
    probe=str(factor(sgnpoly(csum(a,b),x,y)/(sc**2*sgnpoly(D4,x,y))))
    traces={str(j):str(factor(sgnpoly(tr3(j,j,j),x,y)/(sc*sgnpoly(DH,x,y))))for j in range(48)}
    t0=sorted(set(traces.values()))
    status=dict(source_sha256=hashlib.sha256(blob).hexdigest(),
      status='PASS',shape=[4,4,4],ordinary_products=48,numerator_monomials=len(N),denominator_monomials=len(D),
      maximum_absolute_integer_bound=nmax,cleared_Brent_coefficients=4096*len(set(out)|set(DH)),
      denominator_factored=str(factor(sgnpoly(D,x,y))),independent_normalized_tangents=2,
      fixed_U_rank_one_ray_stabilizer_rank=[15,15],fixed_U_rank_one_count=32,exact_gauge_slice=True,individual_trace_values=t0,
      two_slot_fractional_candidates_at_origin=old,sample_surviving=len(candidates),exact_constant_nonintegral=sure,
      prior_probe_32_34=probe)
    txt=json.dumps(status,indent=2)+'\n';Path('replay-D881-surface-and-arithmetic.json').write_text(txt)
    print(hashlib.sha256(txt.encode()).hexdigest(), {k:(len(v) if k=='exact_constant_nonintegral' else v)for k,v in status.items()})
    print('example',sure[:6])
if __name__=='__main__':main()
