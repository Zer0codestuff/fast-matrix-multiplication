"""Exact Schur complement equations for the six eight-pin residual affine families."""
from pathlib import Path
import collections as co,itertools as it,json,time
import sympy as sp
def mat(A):return sp.Matrix(A).applyfunc(sp.Rational)
def fmt(A):return [[str(v)for v in r]for r in A.tolist()]
def eval_eq(E,U,V):
    A=E.extract(U,V);D=A.inv()
    B=E[:,V]*D;R=E-B*E[U,:]
    return [t.expand()for t in R if t]
def sym_res(K):
    X=mat(K['T']);A=mat(K['A']);B=X.copy()
    w=sp.symbols('w0:48')
    for j in range(8):
       for k,col in enumerate(K['paired_cols'][j]):
          for i in range(A.rows):
             z=A[i,j]
             if z:B[i,col]+=z*w[6*j+k]
    U,V=K['fixed']['rows'],K['fixed']['cols']
    F=X.extract(U,V);J=list(F.rref()[1]);I=list(F[:,J].T.rref()[1])
    U=[U[i]for i in I];V=[V[j]for j in J];D=B.extract(U,V)
    assert len(U)==len(V)==5 and D.det()and not D.free_symbols
    return B,w,U,V
def clean(E,vs):
    E=list(dict.fromkeys(t.expand()for t in E if t.expand()!=0))
    vs=list(vs);S={}
    while True:
       if any(not t.free_symbols for t in E):return dict(status='contradiction',sub=S,ideal=E,variables=vs)
       L=[t for t in E if sp.Poly(t,*vs).total_degree()==1]
       if not L:break
       z=next(iter(sp.linsolve(L,vs)),())
       if not z:return dict(status='contradiction',sub=S,ideal=E,variables=vs)
       d={v:t for v,t in zip(vs,z)if v!=t}
       if not d:break
       S={v:t.subs(d,simultaneous=True)for v,t in S.items()}
       S.update(d);vs=[v for v in vs if v not in d]
       E=list(dict.fromkeys(t for f in E if (t:=f.subs(d,simultaneous=True).expand())!=0))
    return dict(status='linear_done',sub=S,ideal=E,variables=vs)
def main():
 P=json.loads(Path('FMM-A1739-new-10cubed-eight-pin-completion-shape-result.json').read_text())
 D=[]
 for g in P:
    B,w,U,V=sym_res(g)
    E=eval_eq(B,U,V)
    K=clean(E,w);F=K['ideal'];W=K['variables']
    C=dict(terms=len(E),remaining=len(F),variables=len(W))
    if K['status']!='contradiction' and F:
       G=sp.groebner(F,*W,order='grevlex',method='f5b')
       F=list(G);C['gb_count']=len(F)
       if F==[1]:K['status']='contradiction'
    print(g['I'][0],K['status'],C,'basis first',list(map(str,F[:5])),flush=True)
    D.append(dict(I=g['I'],rows=U,cols=V,status=K['status'],stats=C,sub={str(v):str(t)for v,t in K['sub'].items()},
                  residual_basis=list(map(str,F)),variables=list(map(str,W))))
 with Path('FMM-A1740-eight-pin-rank5-completion-ideal-result.json').open('x')as file:json.dump(D,file,indent=2)
if __name__=='__main__':main()
