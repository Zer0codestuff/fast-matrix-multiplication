"""Linear and projective equations for seven/eight-packet saturation tests."""
from fmm_a1880_crossing_eight_native_slice_obstruction import *
def annih(V):
 return sp.Matrix.hstack(*V.T.nullspace()).T if V.T.nullspace() else sp.zeros(0,V.rows)
def prep(F,axis):
 a,b,c=axis;C=span(T[c]for U in F for T in U)
 D=[sector(U,C,a,b,c)for U in F];out=[]
 for V,d,P,N in D:
  M=[sp.Matrix(d[1],d[2],lambda i,j:sp.Rational(V.get((k,i,j),0)))for k in range(d[0])]
  Nb=annih(sp.Matrix.hstack(*N))if N else sp.eye(d[1]);Nc=annih(sp.Matrix.hstack(*(Q.T for Q in N)))if N else sp.eye(d[2])
  X=sp.Matrix.vstack(*[Nb*Q for Q in M]);Y=sp.Matrix.vstack(*[Nc*Q.T for Q in M])
  out.append([M,N,X,Y])
 return out
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100:continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);X=sp.Matrix.vstack(*[z[2]for z in L]);Nc=X.nullspace();Nb=[z[3].nullspace()for z in L]
  print(J,t['c'],'shape',(d[A[0]],d[A[1]],d[A[2]]),'C ann',len(Nc),'B ann',list(map(len,Nb)),'C',Nc,flush=True)
  R.append(dict(E=J,block=k,cut=t['c'],C_ann_upper=len(Nc),B_ann_upper=list(map(len,Nb))))
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  L=prep(F,A);X=sp.Matrix.vstack(*[z[2]for z in L]);Nc=X.nullspace();Nb=[z[3].nullspace()for z in L]
  print('full',k,'Cann',len(Nc),'Bann',Nb,flush=True)
  R.append(dict(E=None,block=k,C_ann_upper=len(Nc),B_ann_upper=list(map(len,Nb))))
 with open('FMM-A1881-native-slice-annihilator-screen-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
