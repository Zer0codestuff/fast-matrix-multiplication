"""Exact three-dimensional rational stabilizer torus in the DPS201 six-term cell."""
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
from collections import Counter
import math,json
import numpy as np
from sympy import Matrix, Rational
from flint import nmod_mat
from audit_F_DPS201_rank17_tangent import T as O
from invariant_gauge import norm

mod=65521
def rt(a):a=Q(a);return Rational(int(a.numerator),int(a.denominator))
def f(a):a=Q(a);return a.numerator*pow(a.denominator,-1,mod)%mod

def setup():
    D=json.load(open('audit_F_DPS201_rank17_stabilizers_result.json'))
    ind=D[0]['local_support'];A=[];W=[];basis=[];Ca=[]
    for ax in range(3):
        F=[Matrix(g['generators'][ax]) for g in D[:3]]
        assert all((E*G-G*E).is_zero_matrix for E,G in combinations(F,2))
        G=F[1];L=[s[2][0] for s in G.eigenvects()]
        assert len(L)==4
        U=Matrix.hstack(*L);Z=[U.inv()*G*U for G in F]
        assert all(z.is_diagonal() for z in Z)
        basis.append(U)
        E=Matrix(D[0]['local_basis_E'][ax]).T
        W.append(E*U)
        A.append([[Q(z[i,i]) for z in Z] for i in range(4)])
        _,ix=W[-1].T.rref();ix=list(ix);I=W[-1][ix,:].inv()
        Ca.append((ix,I))
    d=[math.lcm(*(x[j].denominator for C in A for x in C)) for j in range(3)]
    weights=[[[int(v*e) for v,e in zip(x,d)] for x in C] for C in A]
    F0=[[[Q(v)*(w if ax==2 else 1) for v in x] for ax,x in enumerate(V)] for w,*V in O]
    coords=[]
    for i,f0 in enumerate(F0):
        F=[]
        for ax,z in enumerate(f0):
            ix,I=Ca[ax]
            q=I*Matrix([rt(z[j]) for j in ix])
            F.append([Q(w) for w in q] if W[ax]*q==Matrix([rt(w) for w in z]) else None)
        coords.append(F)
    assert all(all(x is not None for x in coords[i]) for i in ind)
    # Exact torus invariance: every local tensor weight with nonzero
    # coefficient must be the trivial character.
    odd=[]
    for i,j,k in product(range(4),repeat=3):
        s=sum(coords[h][0][i]*coords[h][1][j]*coords[h][2][k] for h in ind)
        if s:
            e=tuple(a+b+c for a,b,c in zip(weights[0][i],weights[1][j],weights[2][k]))
            assert e==(0,0,0)
            odd.append((i,j,k,str(s)))
    return ind,coords,weights,W,F0,odd

def eqs(W,A,coords,ind):
    sys=[]
    for i in ind:
        for j in range(len(coords)):
            if j in ind:continue
            for ax in range(3):
                u=coords[i][ax];v=coords[j][ax]
                if v is None or [bool(x) for x in u]!=[bool(x) for x in v]:continue
                supp=[k for k,z in enumerate(u) if z]
                p=supp[0];L=[]
                for k in supp[1:]:
                    e=tuple(a-b for a,b in zip(W[ax][k],W[ax][p]))
                    r=v[k]*u[p]/(u[k]*v[p])
                    L.append((e,str(r)))
                sys.append(dict(i=i,j=j,axis=ax,monomial_equalities=L))
    return sys

def apply(g,ind,coords,W,F0,t):
    X=[[v.copy() for v in A] for A in F0]
    for i in ind:
        for ax,V in enumerate(g):
            y=[b*math.prod(q**e for q,e in zip(t,v)) for b,v in zip(coords[i][ax],V)]
            X[i][ax]=list(map(Q,W[ax]*Matrix([rt(p) for p in y])))
    return X

def scout(ind,coords,g,W,F0):
    # Precompute the degree-free monomial actions on each factor.
    R=[[[f(v) for v in w] for w in r] for r in F0]
    W0=[np.asarray(z.tolist(),dtype=object) for z in W]
    weights=[np.asarray(v,dtype=np.int64) for v in g]
    E=[np.asarray([[f(b) if b is not None else 0 for b in a] for a in [coords[i][k] for i in ind]],dtype=np.int64) for k in range(3)]
    U=[np.array([[f(x) for x in row] for row in z],dtype=np.int64) for z in W0]
    R=np.array(R,dtype=np.int64)
    def action(t):
        M=R.copy()
        for ax in range(3):
            T0=[[pow(f(a),int(e),mod) for a,e in zip(t,w)] for w in weights[ax]]
            q=np.prod(np.array(T0,dtype=np.int64),axis=1)%mod
            M[ind,ax,:]=((E[ax]*q%mod)@U[ax].T)%mod
        return M
    grid=sorted({Q(i,j) for i in range(-5,6) if i for j in (1,2,3)})
    hits=[];n=0
    for t in product(grid,repeat=3):
        Z=action(t);n+=1
        for ax in range(3):
            B=Z[:,ax,:];C=Z[:,(ax+1)%3,:]
            F=(B[:,:,None]*C[:,None,:])%mod
            rank=nmod_mat(len(R),64,F.ravel().tolist(),mod).rank()
            if rank<len(R):
                V=apply(g,ind,coords,W,F0,t)
                q=Matrix([[a*b for a,b in product(U0[ax],U0[(ax+1)%3])] for U0 in V]).rank()
                if q==len(R):continue
                d=sum(norm([[(j,v) for j,v in enumerate(f) if v] for f in U0],Q(1))[0].denominator==1 for U0 in V)
                row=dict(parameters=[str(x) for x in t],axis=ax,rank=q,integral=d);hits.append(row)
                print('exact rankloss',row,flush=True)
    return dict(sample_count=n,collapse=hits)
if __name__=='__main__':
    ind,coords,W,Base,F0,E=setup()
    B=eqs(W,Base,coords,ind)
    out=dict(affected=ind,integer_weights=W,exact_nonzero_tensor_weights=E,potential_contacts=B)
    Path('audit_F_DPS201_rank17_local_torus_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v if k!='potential_contacts' else len(v) for k,v in out.items()},flush=True)
    out['search']=scout(ind,coords,W,Base,F0)
    Path('audit_F_DPS201_rank17_local_torus_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['search'],flush=True)
