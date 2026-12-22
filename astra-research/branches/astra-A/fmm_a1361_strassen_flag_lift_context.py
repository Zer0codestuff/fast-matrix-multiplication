"""Extract and identify the middle 2×2 multiplication subquotient under rank-11 saturation."""
import itertools as it,json
from pathlib import Path
import sympy as sp
from fmm_a1336_common_line_substitution import square_slices,eigenlines
from fmm_a1334_independent_spectral_pin_replay import readtensor,comm
def context(idx):
 D=next(a for a in json.loads(Path('FMM-A1360-rectangular-native-scalar-splits-result.json').read_text())if a['idx']==idx)
 H=D['pins'][-1];X=readtensor(H['residual']);d=H['shape'];h=d.index(4);M=square_slices(X,d,h)
 W=M[0]+2*M[1]+3*M[2]+7*M[3];assert W.det()
 Y=[A*W.inv()for A in M];C=[comm(A,B)for A,B in it.combinations(Y,2)]
 K=sp.Matrix.vstack(*C).nullspace();L=sp.Matrix.hstack(*C).columnspace()
 el=eigenlines(K,Y);er=eigenlines(sp.Matrix.hstack(*C).T.nullspace(),[A.T for A in Y])
 assert len(el)==len(er)==2 and not(el.keys()&er.keys()) and len(K)==2 and len(L)==6
 assert all(sp.Matrix.hstack(*L,*K).rank()==6 for k in K)
 assert any(A.rank()==6 for A in C)
 G=list(next(iter(V))for V in el.values())
 for v in L:
    if sp.Matrix.hstack(*G,v).rank()>len(G):G.append(v)
 E=sp.Matrix.vstack(*(next(iter(V)).T for V in er.values()))
 for i in range(2):
    b,p=E.gauss_jordan_solve(sp.eye(2)[:,i]);G.append(b.subs(dict.fromkeys(p,0)))
 G=sp.Matrix.hstack(*G);Z=[G.inv()*A*G for A in Y]
 assert all(G.inv()*A*G==B for A,B in zip(Y,Z))
 assert all(V[:2,:2].is_diagonal()and V[6:,6:].is_diagonal()and V[2:,:2]==sp.zeros(6,2)and V[6:,:6]==sp.zeros(2,6)for V in Z)
 # Permute middle dimensions into the two invariant output columns, each acted upon by a 2×2 coefficient matrix.
 Q=sp.eye(4)[:,[0,2,1,3]]
 Z0=[Q.T*V[2:6,2:6]*Q for V in Z]
 assert all(V[:2,2:]==sp.zeros(2)and V[2:,:2]==sp.zeros(2)for V in Z0)
 F=[V[:2,:2]for V in Z0];F1=[V[2:,2:]for V in Z0]
 J=sp.Matrix(16,4,lambda i,j:(F1[i//4]*sp.eye(4)[:,j].reshape(2,2)-sp.eye(4)[:,j].reshape(2,2)*F[i//4])[i%4])
 H=next(v.reshape(2,2)for v in J.nullspace()if v.reshape(2,2).det())
 P=sp.diag(sp.eye(2),Q*sp.diag(sp.eye(2),H),sp.eye(2))
 Z=[P.inv()*V*P for V in Z];G=G*P
 assert all(V[2:6,2:6]==sp.diag(S,S)for V,S in zip(Z,F))
 return Z,M,W,G,F,D
def main():
 R=[]
 for idx in (3,12):
    Z,M,W,G,F,D=context(idx);print('index',idx,'coef-det',sp.Matrix([list(A)for A in F]).det(),flush=True)
    hh=lambda M:[[i,j,str(M[i,j])]for i,j in it.product(range(M.rows),range(M.cols))if M[i,j]]
    R.append(dict(idx=idx,canonical=[hh(A)for A in Z],middle=[hh(A)for A in F],inverse_left=hh(G),inverse_right=hh(G.inv()*W)))
 with Path('FMM-A1361-strassen-flag-lift-context-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
