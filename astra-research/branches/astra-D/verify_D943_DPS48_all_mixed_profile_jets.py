#!/usr/bin/env python3
"""Check all mixed Taylor coefficients, not only generic lines, of seven-parameter profile."""
from pathlib import Path
import numpy as np, math, hashlib, json
from itertools import product,combinations,permutations
from flint import fmpz,fmpz_mat,fmpq
from verify_D873_DPS48_full_tangent import raw,mod
from scout_D935_DPS48_short_palette_kernel import prepare

def mons(d,n):
    if n==1:return [(d,)]
    return [(x,*m)for x in range(d+1)for m in mons(d-x,n-1)]
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def all_le(m):return product(*(range(d+1) for d in m))
def intshape(A):
    return int(np.max(np.abs(A)))
def toint(A):
    if intshape(A)<2**62:return A.astype(np.int64)
    return A.astype(object)
def acc_dtype(b):return np.int64 if b<2**62 else object
def eq(A,B,C,I,sg):
    bd=intshape(A)*intshape(B)*intshape(C)*16
    dt=acc_dtype(bd)
    A,B,C=(X.astype(dt,copy=False)for X in [A,B,C])
    R=np.einsum('ti,tj,tk->ijk',A[:,0],B[:,1],C[:,2]).reshape(-1)
    K=(A.reshape(48,16)[:,I[:,0]]*B.reshape(48,16)[:,I[:,1]]*C.reshape(48,16)[:,I[:,2]]*sg)
    return np.r_[R,np.sum(K.reshape(48,16,6),axis=2).reshape(-1)]

def setup():
    TT,ds,J=raw();T=TT[32:].astype(np.int64)
    I=[];sg=[]
    for s in combinations(range(4),3):
      for t in combinations(range(4),3):
        for j in permutations(range(3)):
            i=s[0]*4+t[j[0]];k=s[1]*4+t[j[1]];l=s[2]*4+t[j[2]]
            I.append((i,k,l));sg.append((-1)**sum(j[a]>j[b]for a,b in combinations(range(3),2)))
    I=np.array(I,np.intp);sg=np.array(sg,np.int64)
    JJ=np.zeros((768,768),np.int64)
    for j,row in enumerate(T.reshape(48,16)):
      for k,((u,v,w),s) in enumerate(zip(I,sg)):
        JJ[16*j+k//6,16*j+u]+=s*row[v]*row[w]
        JJ[16*j+k//6,16*j+v]+=s*row[u]*row[w]
        JJ[16*j+k//6,16*j+w]+=s*row[u]*row[v]
    M=np.vstack((J[32*48:].T.astype(np.int64),JJ));assert M.shape==(4864,768)
    D0=json.loads(Path('verify-D896-fixed-rank-two-core-jets.json').read_bytes())
    cols=D0['selected_analytical_solve_cols'];rows=D0['selected_equations'];f=D0['parameter_coord']
    M0=M[:,cols];Hf=fmpz_mat(735,735,M0[rows].reshape(-1).tolist()).inv()
    L=math.lcm(*(int(x.denominator)for x in Hf.entries()))
    H=np.array([int(x*L)for x in Hf.entries()],dtype=object).reshape(735,735)
    print('inverse denominator',L,'width',intshape(H).bit_length(),flush=True)
    return T,int(np.prod(ds)),M0,M[:,f],H,L,I,sg,rows,cols,f

def coeffs(Y,D,N):
    C=[]
    for V,h in zip(Y,D):
        ds=math.lcm(*(int(q.denominator)for A in V.flat for q in A.to_dict().values()))
        assert h[0,0]==-1
        H=h.to_dict()
        assert all(q.denominator==1 for q in H.values())
        U={m:np.array([int(ds*a[m])for a in V.flat],object).reshape(33,4,4)for k in range(N+1)for m in mons(k,2)}
        A={}
        for m,f in U.items():
            B=-f.copy()
            for u,q in H.items():
                if u==(0,0):continue
                l=diff(m,u)
                if min(l)<0:continue
                B+=int(q)*A[l]
            A[m]=toint(B)
        C.append((A,ds))
    print('target vertex clearers',[d for A,d in C],flush=True)
    return C
def resid(C,m,ds):
    if m[-1]:return np.zeros(4864,np.int64),1
    L=[R[m[2*i:2*i+2]]for i,(R,d) in enumerate(C)]
    U,V,W=L;U=U.copy();U[1:]*=-1
    dt=acc_dtype(33*ds*math.prod(intshape(X)for X in L))
    A=np.einsum('hij,hkl,hmn->ilknmj',U.astype(dt,copy=False),V.astype(dt,copy=False),W.astype(dt,copy=False)).reshape(-1)*ds
    return np.r_[A,np.zeros(768,dtype=dt)],math.prod(d for R,d in C)

def main(N):
    T,ds,M,mf,H,D,I,sg,rows,cols,f=setup()
    Y,_,Q,_,_,_,_=prepare()
    V=coeffs(Y,Q,N);zero=(0,)*7
    A,k=resid(V,zero,ds);assert np.array_equal(A,k*eq(T,T,T,I,sg))
    C={zero:(T,1)}
    checks=[];direct=0
    for n in range(1,N+1):
      maxd=0
      for m in mons(n,7):
        rhs,den=resid(V,m,ds)
        L=[]
        for i in all_le(m):
            if i==m:continue
            u=diff(m,i)
            for j in all_le(u):
                k=diff(u,j)
                if j==m or k==m:continue
                a,d=C[i];b,e=C[j];c,g=C[k]
                L.append((a,b,c,d*e*g))
        q0=math.lcm(den,*(d for a,b,c,d in L))
        bd=intshape(rhs)*(q0//den)+16*sum((q0//d)*intshape(a)*intshape(b)*intshape(c)for a,b,c,d in L)
        dt=acc_dtype(bd)
        rhs=rhs.astype(dt,copy=False)*(q0//den)
        for a,b,c,d0 in L:
            rhs-=eq(a,b,c,I,sg).astype(dt,copy=False)*(q0//d0)
        if m==(0,)*6+(1,):rhs-=mf*q0
        # Exact left solve, then verify every equation, not just the selected rows.
        bd2=735*intshape(H)*intshape(rhs)
        dt2=acc_dtype(bd2);v=H.astype(dt2,copy=False)@rhs[rows].astype(dt2,copy=False)
        bd3=max(D*intshape(rhs),735*intshape(v)*intshape(M));dt3=acc_dtype(bd3)
        E=M.astype(dt3,copy=False)@v.astype(dt3,copy=False)-D*rhs.astype(dt3,copy=False)
        assert not np.any(E),(m,np.flatnonzero(E)[:10])
        Q0=np.zeros(768,object);Q0[cols]=v;den=q0*D
        if m==(0,)*6+(1,):Q0[f]=den
        g=math.gcd(den,*list(map(int,Q0)));Q0//=g;den//=g
        C[m]=toint(Q0.reshape(16,3,16)),den
        maxd=max(maxd,den.bit_length())
        direct+=4864
      checks.append(dict(order=n,monomials=len(mons(n,7)),max_denominator_bit_length=maxd))
      print(checks[-1],direct,flush=True)
    out=dict(unknowns=768,gauge_slots=32,normalized_free_chart_coordinate=f,jacobian_rank=735,
             max_total_order=N,checks=checks,all_exact_coefficients_zero=direct,
             normalized_core_jets=[[list(m),d,[[int(i),int(A.reshape(-1)[i])]for i in np.flatnonzero(A)]] for m,(A,d) in C.items()])
    st=json.dumps(out,separators=(',',':'))+'\n'
    f='verify-D943-DPS48-all-seven-profile-jets-order'+str(N)+'.json';Path(f).write_text(st)
    print(f,hashlib.sha256(st.encode()).hexdigest(),direct,flush=True)
if __name__=='__main__':
    import sys
    main(int(sys.argv[1])if len(sys.argv)>1 else 4)
