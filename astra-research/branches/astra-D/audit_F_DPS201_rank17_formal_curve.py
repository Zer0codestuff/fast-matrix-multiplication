"""Exact rational formal slice along the fourth DPS201 rank17 tangent."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import math,json,sys
import numpy as np
from flint import fmpz_mat
from audit_F_DPS201_rank17_tangent import T,mod
from packet_18_exact_segre_locus import reconstruct
from packet_18_minimal_quadratic_repair import piv

def conv(a,b,c):
    return a[:,None,None]*b[None,:,None]*c[None,None,:]

def retA():
    A=[[np.asarray(z,dtype=object)*(int(w) if k==2 else 1) for k,z in enumerate(F)] for w,*F in T]
    L=[(j,k,i) for j,(_, *F) in enumerate(T) for k,f in enumerate(F) for i in range(len(f))
       if k==2 or i!=next(x for x,v in enumerate(f) if v)]
    H=[]
    for j,k,h in L:
        F=A[j].copy()
        F[k]=np.zeros(len(F[k]),dtype=object);F[k][h]=1
        H.append(conv(*F).ravel())
    return A,L,np.asarray(H,dtype=np.int64).T

def residual(n,S,D):
    A=np.zeros((8,8,8),dtype=object)
    K=[]
    for r in range(n):
        for s in range(n-r+1):
            t=n-r-s
            if s>=n or t>=n:continue
            K.append((r,s,t,D[r]*D[s]*D[t]))
    d=math.lcm(*(z for *_,z in K))
    for i,j,k,q in K:
        l=0
        if d%q:raise RuntimeError('invalid common denominator')
        for s in range(len(T)):
            A+=conv(S[i][s][0],S[j][s][1],S[k][s][2])*(d//q)
    return A.ravel(),d

def exact_solve(S,cols,rows,Inv,y,d,common):
    rhs=y[rows].tolist()
    R=Inv*fmpz_mat(len(rows),1,[int(a) for a in rhs])
    z=[Q(-int(R[i,0]),d*common) for i in range(len(cols))]
    cap=math.lcm(*(t.denominator for t in z))
    v=np.array([int(t*cap) for t in z],dtype=object)
    if (S@v*d!= -y*cap).any():return None
    return z,cap

def main(depth=7):
    G=json.load(open('audit_F_DPS201_rank17_tangent_result.json'))['extra_tangent_witnesses_mod_prime']
    A,L,H=retA()
    cols=piv(H);S=H[:,cols];rows=piv(S.T);assert len(cols)==len(rows)==370
    def ff(m):return fmpz_mat(m.shape[0],m.shape[1],m.ravel().tolist())
    J=ff(S[rows,:])
    # Cached inverse as a common-denominator exact integer matrix.
    I=J.inv()
    common=math.lcm(*(int(I[i,j].denominator) for i in range(len(cols)) for j in range(len(cols))))
    Inv=fmpz_mat(len(cols),len(cols),[int(I[i,j]*common) for i in range(len(cols)) for j in range(len(cols))])
    print('inverse denominator',common,flush=True)
    full=[]
    for u in range(len(G)):
        mu=G[u];W=[(a,reconstruct(b,mod)) for a,b in mu]
        assert all(q is not None for t,q in W)
        d=math.lcm(*(a.denominator for t,a in W))
        Z=[[np.zeros(8,dtype=object) for _ in range(3)] for i in T]
        for (i,k,h),a in W:Z[i][k][h]=int(a*d)
        S0=[A,Z];D=[1,d]
        co=[r for r in W];series=[[(tuple(t),str(v)) for t,v in W]]
        y,b=residual(2,S0,D)
        q=exact_solve(S,cols,rows,Inv,y,b,common)
        print(u,'second order',q is not None,flush=True)
        if q is None:
            full.append(dict(tangent=u,second_order=False));continue
        maxdepth=depth if u==3 else 2
        for n in range(2,maxdepth+1):
            y,b=residual(n,S0,D)
            q=exact_solve(S,cols,rows,Inv,y,b,common)
            if q is None:
                print(u,'stop',n,flush=True);break
            zz,cap=q
            Z=[[np.zeros(8,dtype=object) for _ in range(3)] for i in T]
            coeff=[]
            for j,r in zip(cols,zz):
                if not r:continue
                i,k,h=L[j];Z[i][k][h]=int(r*cap);coeff.append((L[j],str(r)))
            S0.append(Z);D.append(cap);series.append(coeff)
            print(u,'order',n,'den',cap,'nonzero',len(coeff),flush=True)
        obj=dict(tangent=u,second_order=True,certified_order=len(series),series=series,
                 free_coordinates=[L[i] for i in range(len(L)) if i not in set(cols)])
        full.append(obj)
        Path('audit_F_DPS201_rank17_formal_curve_result.json').write_text(json.dumps(full,indent=2)+'\n')
if __name__=='__main__':main(*map(int,sys.argv[1:]))
