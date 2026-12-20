"""Parameterized one-defect pair-span under units in the colour factor."""
from sympy import symbols,Matrix,factor,QQ,Poly
from pathlib import Path
import json
p,t,u,k=symbols('p t u k');D=(p-1)*(p+3);l=p+2
M=Matrix([[1,l-1],[0,2]])
G=[M.T*Q*M for Q in (Matrix([[l,-1],[-1,2]]),Matrix([[2,-1],[-1,l]]))]
def F(A,B):return [A[0]*B[0]+D*A[1]*B[1],A[0]*B[1]+A[1]*B[0]]
def L(A,B,k):return (Matrix(A).T*G[k]*Matrix(B))[0]
def compact(A):
    U=[A]
    for _ in range(3):U.append(F(U[-1],[1,t]))
    M=Matrix([[factor(L(U[0],U[2],i)+L(U[1],U[1],i)),factor(L(U[1],U[3],i)+L(U[2],U[2],i))]for i in range(2)])
    return factor(M.det())
J=[]
for a in ([1,u],[1,-t],[1,t],[-D*t,1],[D*t,1]):
    D0=compact(a);print(a,D0,flush=True);J.append((list(map(str,a)),str(D0)))
Path('B-E35-CROWN3-CYCLIC-HANKEL-DEFECT-PARAM.json').write_text(json.dumps(J,indent=2)+'\n')
