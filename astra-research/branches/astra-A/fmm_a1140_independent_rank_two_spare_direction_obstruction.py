"""Audit universal linear confinement of the best bank flat's missing direction."""
import json
from pathlib import Path
import sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'))
A0=json.load(open('FMM-A1137-rank-two-affine-repair-1-a.json'))
C0=json.load(open('FMM-A1136-rank18-one-missing-slice-subflats.json'));assert C0['complete'] and len(A0)==C0['found']==2
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def meet(U,V):
    A=st(V.T.nullspace(),V.rows).T*U
    return U*st(A.nullspace(),U.cols)
def check(E):
    J=E['flat_bank_indices'];C=read(E['missing_slice']);du,dv=C.shape;X=sp.eye(du);Y=sp.eye(dv)
    K=C0['candidates'][E['index']];assert K['bank_indices']==J and C==read(K['missing_slice'])
    A,B=[st([sp.Matrix(Z['bank'][j][k])for j in J],(du,dv)[k])for k in (0,1)]
    M=st([(A[:,j]*B[:,j].T).reshape(du*dv,1)for j in range(len(J))],du*dv)
    H=M.row_join(C.reshape(du*dv,1));assert M.rank()==18 and H.rank()==19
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
            W=P*C*Q.T;assert W.rank()==2
            V=st(W.columnspace(),W.rows);U=st(W.T.columnspace(),W.cols)
            X=X*st((st(V.T.nullspace(),V.rows).T*P*X).nullspace(),X.cols)
            Y=Y*st((st(U.T.nullspace(),U.rows).T*Q*Y).nullspace(),Y.cols)
        assert [X.cols,Y.cols]==z['dimensions']
    q=E['proof'];assert q
    if q['kind']=='rank-three-projected-missing-slice':
        P,Q=read(q['left']),read(q['right']);J0=q['split'];J1=[i for i in range(len(J))if i not in J0]
        assert not any(P*A[:,J0]) and not any(Q*B[:,J1]) and (P*C*Q.T).rank()>=3
    elif q['kind']=='one-factor-vanishes':
        assert not X.cols or not Y.cols
    else:
        assert q['kind']=='no-transverse-linear-section'
        N=sp.kronecker_product(X,Y)
        assert 19+N.cols-H.row_join(N).rank()==18+N.cols-M.row_join(N).rank()
    return dict(index=E['index'],proof=q['kind'],factor_dims=[X.cols,Y.cols],verified=True)
out=[]
for E in sorted(A0,key=lambda z:z['index']):
    q=check(E);out.append(q);print(q,flush=True)
d=dict(helpers=Z['helpers'],side=1,verified=True,bank_side_dyads=43,remaining_rank=18,retained_target_slice_rank=12,
       target_products=20,completed_subflats=2,proofs=out)
with Path('FMM-A1140-independent-rank-two-spare-direction-obstruction.json').open('x')as file:json.dump(d,file,indent=2);file.write(chr(10))
print('TOTAL',len(out),flush=True)
