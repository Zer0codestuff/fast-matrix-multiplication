"""Independently identify all four short-C3 hosts with the same stiff/soft normal form."""
from fmm_a1936_short_C3_widths_native_replay import *
def flatten(L):return sp.Matrix.hstack(*[sp.Matrix(list(V))for V in L])
def main():
 S,*_=frame();R=[]
 E=sp.eye(3).columnspace();g=E[2]-E[1]
 y,z,x,t=sp.symbols('y z x t')
 ST=sp.Matrix([[x,0,0],[-y,z,y],[0,t,y]])
 ST=[ST.diff(u)for u in [x,y,z,t]]
 SF=[E[0]*g.T,(E[0]+E[1])*(E[0]-g).T,E[1]*E[1].T,E[2]*E[0].T]
 W=[ST,SF]
 N=[annih(flatten(V))for V in W]
 B0=sp.Matrix(sp.symbols('b:9')).reshape(3,3);xx=sp.symbols('p:3')
 expected=[g,E[0]-g,E[1],E[0]]
 for J,t,k,g0,w,K,X,d in targets():
  if J[0]<100 or tuple(sorted(d))!=(3,6,8):continue
  old=[len(span(S[i][h]for i in g0))for h in range(3)];F=make(S,g0,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);i=next(i for i,(_,N0,_,_)in enumerate(L)if len(N0)==3)
  V=[L[i][0],L[1-i][0]]
  rr,I=r1span(V[1]);assert rr==4
  RR=[]
  for h,G in enumerate(I):
   sol=sp.solve([sp.sympify(v,locals={str(x):x for x in xx})for v in G],xx,dict=True)
   for s in sol:
    P=mat(V[1],sp.Matrix([*xx[:h],1,*xx[h:]]).subs(s))
    c0=sp.Matrix(next(P[i,:]for i in range(3)if any(P[i,:]))).T
    c0=c0/next(u for u in c0 if u)
    if c0 not in RR:RR.append(c0)
  assert len(RR)==4
  src=next(sp.Matrix.hstack(*[RR[i]for i in I0])for I0 in it.combinations(range(4),3)if sp.Matrix.hstack(*[RR[i]for i in I0]).det())
  found=None
  for P in it.permutations(expected,3):
   for s in it.product([1,-1],repeat=3):
    dst=sp.Matrix.hstack(*[v*q for v,q in zip(P,s)])
    if not dst.det():continue
    C=(dst*src.inv()).T
    if not all(any((u.T*C).col_join(v.T).rank()==1 for v in expected)for u in RR):continue
    Bs=[]
    for j in [0,1]:
     eq=sp.Matrix.vstack(*[N[j]*sp.Matrix(list(B0*M*C))for M in V[j]])
     null=sp.linear_eq_to_matrix(list(eq),list(B0))[0].nullspace()
     M=[sp.Matrix(3,3,list(x))for x in null]
     B=next((H for w in it.product([0,1,-1],repeat=len(M))
        if (H:=sum((u*V0 for u,V0 in zip(w,M)),sp.zeros(3,3))).det()),None)
     if B is None:break
     Bs.append(B)
    if len(Bs)==2:
     found=(C,Bs);break
   if found:break
  assert found is not None,J
  C,B=found
  assert all((N[j]*flatten([B[j]*M*C for M in V[j]]))==sp.zeros(5,4)for j in range(2))
  R.append(dict(target=J,short_core=k,perm=A,C=C.tolist(),B=[M.tolist()for M in B]))
  print(J,C,B,flush=True)
 with open('FMM-A1947-short-C3-canonical-joint-host-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
