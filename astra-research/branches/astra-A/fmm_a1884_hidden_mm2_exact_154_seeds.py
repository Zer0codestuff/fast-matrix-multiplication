"""Insert explicit Strassen seven-product tapes for the hidden old core."""
from fmm_a1881_native_slice_annihilator_screen import *
from fmm_a1868_remaining_lost_line_constructive_slices import short
def v(A,u):
 R={}
 for q,x in zip(u,A):m.add(R,x,Q(str(q)))
 return R
def strassen():
 # row-major A, B and output. All arithmetic exactly over Z.
 return [
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
 ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
 ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
 ]
def materialize(F,axes):
 a,b,c=axes;C=span(T[c]for U in F for T in U)
 D=[sector(U,C,a,b,c)for U in F];L=prep(F,axes)
 N=[];embA=[];embB=[];D0=[]
 for (Ten,d,P,N0),(W,_,_,V) in zip(D,L):
  U=V.nullspace();assert len(U)==1
  X=sp.Matrix.hstack(*[(U[0].T*W0).T for W0 in W]);Z0=X.nullspace();assert len(Z0)==2
  M=[sum((q*W0 for q,W0 in zip(x,W)),sp.zeros(3,4))for x in Z0]
  N1=[]
  for p,q in it.product(range(-3,4),repeat=2):
   if (p,q)==(0,0):continue
   Y=p*N0[0]+q*N0[1]
   dyad=lambda A:{i:Q(str(z))for i,z in enumerate(A)if z}
   if Y.rank()==1 and (not N1 or residue(dyad(Y),pivots([dyad(N1[0])]))):N1.append(Y)
   if len(N1)==2:break
  assert len(N1)==2
  WM=sp.Matrix.hstack(*[sp.Matrix(list(V))for V in W])
  NN=sp.Matrix.hstack(*[WM.gauss_jordan_solve(sp.Matrix(list(R)))[0]for R in N1])
  G=sp.Matrix.hstack(*Z0,NN);assert G.det()
  G=G.inv()
  embA.append([v(P[0],G[i,:])for i in range(2)])
  B0=sp.Matrix.hstack(*[sp.Matrix(list(U))for U in M]);I0=sp.Matrix.hstack(*M).T.rref()[1]
  assert len(I0)==2
  B1=sp.Matrix.hstack(*U[0].T.nullspace());B1=B1*B1[list(I0),:].inv()
  embB.append([v(P[1],B1[:,j])for j in range(2)])
  D0.append(sp.Matrix.vstack(*(Y[list(I0),:]for Y in M)))
  for i,T in enumerate(N1):
   j,k=next((x,y)for x,y in it.product(range(3),range(4))if T[x,y])
   N.append([v(P[0],G[2+i,:]),v(P[1],T[:,k]),v(C,T[j,:]/T[j,k])])
 G=D0[1]*D0[0].inv()
 M=[G[:,i].reshape(2,2)for i in range(4)]
 i,j=next((x,y)for x,y in it.product(range(2),repeat=2)if M[0][x,y])
 p0=M[0][:,j];q0=M[0][i,:]/p0[i];p1=M[2][:,j]/q0[j];q1=M[1][i,:]/p0[i]
 P=p0.row_join(p1);Q0=q0.col_join(q1)
 assert P.det()*Q0.det() and all(M[2*i+j]==P[:,i]*Q0[j,:]for i in range(2)for j in range(2))
 T0=[embA[0],[v(embA[1],P[:,j])for j in range(2)]]
 T1=[embB[0],[v(embB[1],Q0[j,:])for j in range(2)]]
 E0=[T0[k][i]for i in range(2)for k in range(2)]
 E1=[T1[k][j]for k in range(2)for j in range(2)]
 E2=[v(C,D0[0][j,:])for j in range(4)]
 U=[[v(E0,x),v(E1,y),v(E2,z)]for x,y,z in strassen()]
 A0=[None]*3
 for k,h in enumerate(axes):A0[h]=k
 U=[[F[k]for k in A0]for F in U+N]
 assert len(U)==11 and all(all(F)for F in U)
 assert tensor(U)==tensor([V for W in F for V in W])
 return U,[[E0,E1,E2],N,axes]
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 base=tensor(S);R=[];V0=[]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  U,info=materialize(F,A);old=set(H[k]+H[k+3]);B=[V for i,V in enumerate(S)if i not in old]+U
  assert len(B)==154 and tensor(B)==base
  expanding=f'FMM-A1884-hidden-mm2-block{k}-r154.json'
  assert m.brent(B)==36**3
  m.dump_tape(expanding,B,dict(replaced=sorted(old),core=k))
  V0.append(info)
  R.append(dict(seed=expanding,core=k,delta=sorted(old),verified=36**3))
 with open('FMM-A1884-hidden-mm2-exact-154-seeds-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
