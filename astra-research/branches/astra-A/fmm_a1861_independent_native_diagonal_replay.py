"""Recompute all completion impossibilities by an independent row/column
Schur order, and check pairing blocks after explicit changes of variables."""
from fmm_a1860_native_quadric_secant_rank_nine_screen import new,pairing
from fmm_a1858_native_lost_ray_quadric_loci import trial,residual
from fmm_a1849_secant_four_completion_obstruction import basis
import sympy as sp,itertools as it,json,math

def solve(X,Y,r):
 vs=sorted(X.free_symbols|Y.free_symbols,key=str);V=[];steps=[]
 for _ in range(3):
  st=[]
  for F in (X.row_join(Y),X.col_join(Y).T):
   k,W=residual(F);s=r-k+1
   st.append([k,list(W.shape)])
   if s<=0:return True,[*steps,st]
   if s==1:V.extend([a for a in W if a])
   elif math.comb(W.rows,s)*math.comb(W.cols,s)<=1000:
    for I,J in it.product(it.combinations(range(W.rows),s),it.combinations(range(W.cols),s)):
     z=W.extract(I,J).det(method='domain-ge')
     if z:V.append(z)
  steps.append(st)
  P=sp.groebner(V,*vs)
  if list(P)==[1]:return True,steps
  X,Y=[F.applyfunc(lambda q:P.reduce(q)[1])for F in (X,Y)]
 return False,steps

def main():
 R=[]
 for i,(J,T,P) in enumerate(trial()):
  if i not in (0,3):continue
  A,B,C,D=new(T,i);Z=pairing(A,B,C,D)
  x=sp.Matrix(sp.symbols('x:4'));y=sp.Matrix(sp.symbols('y:5'))
  q=[sp.expand((y.T*N*x)[0])for N in Z]
  a,b,c,d=x;u,v,w,s,t=y
  if i==0:
   Q=[a*(v+w)+(c+d)*t,(a-b)*u+d*t,-a*w-(c+d)*s,(a-b)*(-u+v)-d*s]
   S=[[1,0,0,0],[0,0,1,1]];R0=[[1,-1,0,0],[0,0,0,1]]
   F0=[u,t,-w,-s]
  else:
   Q=[b*(u+v)+c*(-w+t),a*(u+v)+(c+d)*t,-b*v+c*(w-s),-a*v-(c+d)*s]
   S=[[0,1,0,0],[0,0,1,0]];R0=[[1,0,0,0],[0,0,1,1]]
   F0=[u+v,t,-v,w-s]
  assert [sp.expand(v)for v in Q]==q
  assert sp.Matrix(S+R0).det()
  assert sp.Matrix(F0).jacobian(y).rank()==4
  L,a,b=basis(B,C,7);W,c,d=basis(B.T,C.T,6)
  assert (a,b)==(c,d) and (a+b)==5 and (B+C).rank()==5
  P,Q=[L.inv()*X*W.inv().T for X in (A,D)]
  assert P[5:,:].rank()==Q[5:,:].rank()==1 and P[5:,:].row_join(Q[5:,:]).rank()==2
  G=[range(a),range(a,a+b)];cases=[]
  for mode in ('four','A6-extra0','A6-extra1','B6-extra0','B6-extra1'):
   rank=4 if mode=='four' else 3
   if mode=='four':mask=set(it.product(G[0],G[0]))|set(it.product(G[1],G[1]))
   else:
    g=int(mode[-1]);mask=set(it.product(G[1-g],G[1-g]))
    mask|=set(it.product(range(7),G[g]))if mode[0]=='A'else set(it.product(G[g],range(6)))
   X,Y=P.copy(),Q.copy()
   for k,l in mask:X[k,l]=sp.Symbol('x%d_%d'%(k,l));Y[k,l]=sp.Symbol('y%d_%d'%(k,l))
   good,steps=solve(X,Y,rank)
   print(J,mode,good,steps,flush=True)
   assert good
   cases.append(dict(mode=mode,steps=steps))
  R.append(dict(E=J,nonzero_A_quotient_ranks=[1,1,2],pairing_coordinate_map=S+R0,forced_row_eqs=list(map(str,F0)),cases=cases))
 with open('FMM-A1861-independent-native-diagonal-replay-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
