"""Parameterized A4×B5×C4 six-packet with all four native dyads outside."""
from fmm_a1893_seven_packet_frozen_pencil_commutators import *
import random
def newFam(k,h):
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)]
 L=prep(F,[d0.index(d)for d in [8,6,4]])
 U,N,X,Y=L[h];V,E,_,Y1=L[1-h]
 r=Y.nullspace()[0]
 flat=lambda M:sp.Matrix(list(M))
 choose=lambda A,B: sp.Matrix.hstack(*map(flat,A+B)).rank()>len(A)+len(B)-1
 Q0=sp.Matrix.hstack(*[(r.T*A).T for A in U]).nullspace()
 Z0=[sum((z*A for z,A in zip(w,U)),sp.zeros(3,4))for w in Q0]
 r1=Y1.nullspace()[0]
 Q1=sp.Matrix.hstack(*[(r1.T*A).T for A in V]).nullspace()
 Z1=[sum((z*A for z,A in zip(w,V)),sp.zeros(3,4))for w in Q1]
 assert choose(Z0,N)and choose(Z1,E)
 G=sp.Matrix.hstack(*r.T.nullspace());D=(G.T*G).inv()*G.T
 zero2=sp.zeros(2,4);zero3=sp.zeros(3,4)
 base=[(D*M).col_join(zero3)for M in Z0]+[zero2.col_join(M)for M in Z1]
 keep=[zero2.col_join(M)for M in E]
 return base,keep
def koszV(M):
 A=len(M);B,C=M[0].shape
 I=list(it.combinations(range(B),2));J=list(it.combinations(range(B),3));J0={j:i for i,j in enumerate(J)}
 Out=sp.zeros(len(J)*C,len(I)*A)
 for a in range(A):
  for i,V in enumerate(I):
   for j in range(B):
    if j in V:continue
    D=J0[tuple(sorted(V+(j,)))];s=(-1)**sum(k<j for k in V)
    for k in range(C):Out[D*C+k,i*A+a]+=s*M[a][j,k]
 return Out
def main():
 R=[]
 for k in range(3):
  for h in range(2):
   base,keep=newFam(k,h)
   O=[]
   for b in range(21):
    r=random.Random(1930+b)
    T=sp.Matrix(4,2,[r.randint(-2,2)for _ in range(8)])if b else sp.zeros(4,2)
    M=[Z+T[j,0]*keep[0]+T[j,1]*keep[1]for j,Z in enumerate(base)]
    rk=koszV(M).rank()
    O.append(dict(parameters=[int(z)for z in T],koszul_rank=rk))
   print(k,h,sorted(set(v['koszul_rank']for v in O)),flush=True)
   R.append(dict(core=k,annihilated_sector=h,cases=O))
 with open('FMM-A1922-full-a4-b5-c4-koszul-pilot-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
