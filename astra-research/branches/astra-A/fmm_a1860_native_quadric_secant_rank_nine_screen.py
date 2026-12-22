"""Needed diagonal and saturated-pairing data for the lost-ray rank-nine test."""
from fmm_a1858_native_lost_ray_quadric_loci import *
from fmm_a1844_saturated_off_diagonal_pairing_obstruction import ker
from fmm_a1849_secant_four_completion_obstruction import basis
from fmm_a1851_six_regular_pencil_completion_masks import schur
from fmm_a1850_secan_four_two_cuts_exact import residual

def new(T,j):
 W=tensor(T);H=[sp.Matrix(7,6,lambda a,b:sp.Rational(W.get((a,b,c),0)))for c in range(4)]
 a,b,c,d=H
 return (a,c,d,b-d) if j==0 else (-c,c+a,d-b,b)
def pairing(A,B,C,D):
 n,m=A.shape;F=A.row_join(B).col_join(C.row_join(D));assert rr(F)==11
 LU=ker(F.T,2*n).T;LV=ker(F,2*m).T
 X=ker(LU[:,:n].col_join(LU[:,n:]),n);Y=ker(LV[:,:m].col_join(LV[:,m:]),m)
 J=list(F.rref()[1]);I=list(F[:,J].T.rref()[1]);G=F.extract(I,J).inv();Z=[]
 for i,j in it.product(range(2),repeat=2):
  X0=sp.zeros(2*n,X.cols);X0[i*n:(i+1)*n,:]=X
  Y0=sp.zeros(2*m,Y.cols);Y0[j*m:(j+1)*m,:]=Y
  Z.append(Y0[J,:].T*G*X0[I,:])
 return Z

def main():
 R=[]
 for i,(J,T,P) in enumerate(trial()):
  if i not in (0,3):continue
  A,B,C,D=new(T,i);Z=pairing(A,B,C,D)
  x=sp.Matrix(sp.symbols('x:'+str(Z[0].cols)));y=sp.Matrix(sp.symbols('y:'+str(Z[0].rows)))
  w=[sp.expand((y.T*N*x)[0])for N in Z]
  print(J,'pairing',w,flush=True)
  W,a,b=basis(B,C,7);Y,c,d=basis(B.T,C.T,6)
  assert (a,b)==(c,d) and (a+b)==5
  P,Q=[W.inv()*X*Y.inv().T for X in (A,D)]
  G=[range(a),range(a,a+b)];res=[]
  for mode in ('four','both5','A6-extra0','A6-extra1','B6-extra0','B6-extra1'):
   rank=4 if mode=='four' else 3
   if mode=='four':mask=set(it.product(G[0],G[0]))|set(it.product(G[1],G[1]))
   elif mode=='both5':mask=set(it.product(range(5),range(5)))
   else:
    g=int(mode[-1]);mask=set(it.product(G[1-g],G[1-g]))
    mask|=set(it.product(range(7),G[g]))if mode[0]=='A'else set(it.product(G[g],range(6)))
   X,Y=P.copy(),Q.copy()
   for k,l in mask:X[k,l]=sp.Symbol('x%d_%d'%(k,l));Y[k,l]=sp.Symbol('y%d_%d'%(k,l))
   vs=sorted(X.free_symbols|Y.free_symbols,key=str);eq=[];last=[]
   for passn in range(2):
    H=[X.row_join(Y),X.col_join(Y).T]
    for F in H:
     e,p=schur(F,rank)
     last.append(p)
     if e:eq.extend(e)
    U=sp.groebner(eq,*vs)
    if list(U)==[1]:break
    X,Y=[F.applyfunc(lambda q:U.reduce(q)[1])for F in (X,Y)]
   print(J,mode,'ideal',list(U)[:8],'piv',last,flush=True)
   res.append(dict(mode=mode,ideal=list(map(str,U)),pivots=last))
  R.append(dict(E=J,pairings=list(map(str,w)),normalized=[[[str(v)for v in r]for r in H.tolist()]for H in (P,Q)],sizes=[a,b],masked=res))
 with open('FMM-A1860-native-quadric-secant-rank-nine-screen-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
