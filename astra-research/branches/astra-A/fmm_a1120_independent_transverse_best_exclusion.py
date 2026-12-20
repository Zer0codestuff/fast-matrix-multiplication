"""Audit universal linear confinement of the best bank flat's missing direction."""
import json
from pathlib import Path
import sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'))
E=json.load(open('FMM-A1118-transverse-rankone-1-best.json'))
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def meet(U,V):
    A=st(V.T.nullspace(),V.rows).T*U
    return U*st(A.nullspace(),U.cols)
J=E['flat_bank_indices'];C=read(E['missing_slice']);du,dv=C.shape;X=sp.eye(du);Y=sp.eye(dv)
A,B=[st([sp.Matrix(Z['bank'][j][k])for j in J],(du,dv)[k])for k in (0,1)]
M=st([(A[:,j]*B[:,j].T).reshape(du*dv,1)for j in range(len(J))],du*dv)
H=M.row_join(C.reshape(du*dv,1));assert M.rank()==19 and H.rank()==20
for z in E['confinement_certificates']:
    if z['kind']=='single-confinement':
        k=z['axis'];f=read(z['f']);U,V,N=(A,B,C)if k==0 else (B,A,C.T)
        J0=[i for i in range(len(J))if any(f*U[:,i])];assert set(J0)<=set(z['active'])
        Q=V[:,z['active']];q=(f*N).T
        assert Q.row_join(q).rank()==Q.rank()+1
        if k==0:Y=meet(Y,Q.row_join(q))
        else:X=meet(X,Q.row_join(q))
    else:
        assert z['kind']=='paired-confinement'
        P,Q=read(z['left']),read(z['right'])
        J0=z['split'];J1=[i for i in range(len(J))if i not in J0]
        assert not any(P*A[:,J0]) and not any(Q*B[:,J1])
        W=P*C*Q.T;assert W.rank()==1
        V=st(W.columnspace(),W.rows);U=st(W.T.columnspace(),W.cols)
        X=X*st((st(V.T.nullspace(),V.rows).T*P*X).nullspace(),X.cols)
        Y=Y*st((st(U.T.nullspace(),U.rows).T*Q*Y).nullspace(),Y.cols)
    assert [X.cols,Y.cols]==z['dimensions']
B=sp.kronecker_product(X,Y);r=H.row_join(B).rank()
assert r==20+B.cols and [X.cols,Y.cols]==[2,2] and E['proof']['kind']=='no-transverse-linear-section'
out=dict(helpers=Z['helpers'],side=1,verified=True,flat_rank=19,extended_slice_rank=20,confined_factor_dimensions=[2,2],intersection_dimension=0)
with Path('FMM-A1120-independent-best-transverse-exclusion.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
