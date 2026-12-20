"""Independent six no-lift checks and local linear completion on regular residues."""
import itertools,json,collections,math
from pathlib import Path
import numpy as np
import sympy as sp
from flint import fmpz_mat,nmod_mat
L0=json.load(open('FMM-A1162-saturated-segre-1-a.json'))['lattice_basis']
A=json.load(open('FMM-A1209-rank2-rational-secant-tangent-cover.json'))
G=json.load(open('FMM-A1231-two-adic-rank2-nonsecant-lifts-d5b.json'))
L=np.array(L0,dtype=np.int64);d,e=15,11
P=sp.Matrix(L0).T
def mb(x):return sum(1<<j for j,t in enumerate(x)if int(t)&1)
def prim(x):
    D=math.lcm(*(int(t.q)for t in x));u=[int(t*D)for t in x]
    g=math.gcd(*u);assert g
    if next(q for q in u if q)<0:g=-g
    return tuple(v//g for v in u)
def rank(v):return fmpz_mat((np.array(v,dtype=np.int64)@L).reshape(d,e).tolist()).rank()
def plus(V,C):return tuple(sum(a*b for a,b in zip(C,row))for row in zip(*V))
def linear_rank2(V):
    h=len(V)
    for k in range(1,4):
        for js in itertools.combinations(range(h),k):
            for coeff in itertools.product((1,-1),repeat=k-1):
                if rank(plus([V[j]for j in js],(1,*coeff)))>2:return False
    return True
def factorfam(v,axis):
    K=(P*sp.Matrix(v)).reshape(d,e)
    U=K.columnspace()if axis==0 else K.T.columnspace()
    V=[prim(x)for x in U]
    D,q=fmpz_mat([list(x)for x in V]).nullspace()
    Z=np.array([[int(D[i,j])for i in range(D.nrows())]for j in range(q)],dtype=np.int64)
    T=L.reshape(len(L),d,e)
    N=(np.einsum('ki,tij->kjt',Z,T)if axis==0 else np.einsum('kj,tij->kit',Z,T)).reshape(-1,len(L))
    Z,k=fmpz_mat(N.tolist()).nullspace()
    return [prim([sp.Integer(Z[i,j])for i in range(len(L))])for j in range(k)]
def cert_basis(V,z,k):
    if not V:return None
    K=sp.Matrix(V).T
    V=[V[j]for j in K.rref()[1]]
    if len(V)!=k:return None
    B=nmod_mat(V,2)
    if B.rank()!=k or B.tolist()==[]:return None
    if nmod_mat([*V,[z>>j&1 for j in range(len(L))]],2).rank()!=k:return None
    if linear_rank2(V):return V
    return None
O=[]
map0={q['mask']:q for q in A['rank2_residues']}
for rec in G:
    z=rec['residue'];t=map0[z]['tangent'];p=rec['pivot_coeff']
    I,J=rec['pivot_rows'],rec['pivot_cols']
    Ii=[i for i in range(d)if i not in I];Jj=[j for j in range(e)if j not in J]
    X=(np.array([z>>j&1 for j in range(len(L))],dtype=np.int64)@L).reshape(d,e)
    K=X[np.ix_(I,J)]%2
    U=X[np.ix_(Ii,J)]@np.array([[K[1,1],K[0,1]],[K[1,0],K[0,0]]],dtype=np.int64)%2
    V=np.array([[K[1,1],K[0,1]],[K[1,0],K[0,0]]],dtype=np.int64)@X[np.ix_(I,Jj)]%2
    rr=[]
    for v in L:
        M=v.reshape(d,e)
        d0=(M[np.ix_(Ii,Jj)] +M[np.ix_(Ii,J)]@V+U@M[np.ix_(I,Jj)]+U@M[np.ix_(I,J)]@V)%2
        rr.append(d0.reshape(-1))
    d0=np.array([v for i,v in enumerate(rr)if i!=p],dtype=np.int64).T
    r=nmod_mat(d0.tolist(),2).rank()
    assert len(L)-1-r==t-1
    # In the actual Schur cube, 3x3 determinants with two selected rows/cols
    # equal the Schur numerator exactly; use literal determinant independent of
    # the congruence enumerator's matrix formula.
    h=[]
    for i,j in itertools.product(Ii,Jj):
        z0=int(fmpz_mat(X[np.ix_(I+[i],J+[j])].tolist()).det())
        assert not z0%2;h.append(z0//2)
    r0=nmod_mat(np.column_stack([d0,h]).tolist(),2).rank()
    no=r0>r
    assert no==(rec['depths'][0][1]==0)
    out=dict(residue=z,tangent=t,empty_mod4=no)
    if not no:
        vals=[w for w,s in rec['exact_centers']]
        M=sp.Matrix(vals)
        k=M.rank()
        out['sample_linear_span']=k
        B=cert_basis(vals,z,t)
        if B is None:
            for v in vals[:30]:
                B=next((x for axis in (0,1)if (x:=cert_basis(factorfam(v,axis),z,t)) is not None),None)
                if B is not None:break
        if B is not None:out['linear_family']=B
    print({k:v if k!='linear_family'else len(v)for k,v in out.items()},flush=True)
    O.append(out)
print('six no-lifts',sum(o['empty_mod4']for o in O),'linear complete',sum('linear_family'in o for o in O),flush=True)
with Path('FMM-A1232-independent-mod4-and-linear-nonsecant-families.json').open('x')as file:
    json.dump(O,file,separators=(',',':'));file.write('\n')
