"""Certified 2+1+1 fiber exclusion for every rank-five line and endpoint."""
from fmm_a1914_hook_rank_five_canonical import *
from fmm_a1908_hook_rank_seven_symbolic import eval_quad
def witness(M):
 p=M.rref(simplify=True)[1];r=M[:,list(p)].T.rref(simplify=True)[1]
 if not p:return sp.Integer(1)
 return M.extract(list(r),list(p)).det().factor()
def fallback(F):
 q=sp.symbols('p:4');m=sp.Matrix([q[i]*q[j]for i in range(4)for j in range(i,4)])
 V=F*m
 X=[];Ps=[]
 for h in range(4):
  s=dict.fromkeys(q[:h],0);s[q[h]]=1
  E=[v for v in V.subs(s)if v]
  if h==3:
   if not E: X.append(sp.Matrix(q).subs(s))
   continue
  for a in sp.solve(E,q[h+1:],dict=True):
   Q=sp.Matrix(q).subs(s).subs(a).applyfunc(sp.factor)
   if any(V.subs(dict(zip(q,Q))).applyfunc(sp.factor)):continue
   w=list(Q.free_symbols)
   if not w:X.append(Q)
   elif len(w)==1 and all(sp.Poly(z,*w).total_degree()<=1 for z in Q):
    Ps+= [Q.subs(w[0],0),Q.diff(w[0])]
 if not Ps:return None
 B=sp.Matrix.hstack(*Ps);P0=B.columnspace()
 if len(P0)!=2:return None
 X=[sp.Matrix(u)for u in canon([list(u)for u in X])if B.row_join(sp.Matrix(u)).rank()>2]
 if len(X)!=2:return None
 return [P0,[X[0]],[X[1]]]
def check(W,U,c,T=None,t=None):
 F,Q,S,P=hook(W,U,c);assert F.rank()==5
 if T is None:
  T=fallback(F)
  if T is None:return dict(state='open-structure',guard=[])
 A=annih(S)
 u=sp.Matrix(list(U)).T;c=sp.Matrix(c)
 PP=sp.Matrix.hstack(*T[0]);XX=T[1][0];YY=T[2][0]
 if (u*mx(P,XX)*c)[0]!=0: XX,YY=YY,XX
 p=[mx(P,z)for z in PP.columnspace()];x=mx(P,XX);y=mx(P,YY)
 ry=(u*y*c)[0]
 assert ry!=0 and all(u*Z==sp.zeros(1,4)for Z in p)and x*c==sp.zeros(6,1)
 B=PP.row_join(XX).row_join(YY);g=[B.det().factor(),ry];assert g[0]
 assert all(eval_quad(F,q).applyfunc(sp.factor)==sp.zeros(F.rows,1)for q in [PP[:,0],PP[:,1],PP[:,0]+PP[:,1],XX,YY])
 Cv=sp.Matrix.hstack(*c.T.nullspace());D=Cv.cols;assert D==3
 rv=lambda T:sp.Matrix(list(T))
 VP=sp.Matrix.hstack(*[A*rv((Z*c)*Cv[:,i].T)for Z in p for i in range(D)])
 JP=sp.Matrix.hstack(*[A*rv(ry*Z-(Z*c)*(u*y))for Z in p])
 JX=A*rv(ry*x-(y*c)*(u*x))
 N=annih(VP);R0=N*JP;r0=N*JX
 g.append(witness(R0));assert R0.rank()==2
 p0,_=R0.gauss_jordan_solve(r0);p0=p0.applyfunc(sp.factor)
 D0=[];K=[];res=dict(state='p0-zero')
 if any(p0):
  a0=(JX-JP*p0).applyfunc(sp.factor);b0=(A*rv((mx(p,p0)*c)*(u*x))).applyfunc(sp.factor)
  D0=sp.Matrix.hstack(*[A*rv((mx(p,p0)*c)*Cv[:,i].T)for i in range(D)])
  K,free=D0.gauss_jordan_solve(a0);assert not free.rows
  assert (D0*K-a0).applyfunc(sp.factor)==sp.zeros(A.rows,1)
  g.extend([witness(VP),witness(D0),witness(a0.row_join(b0)),next(a for a in p0 if a)])
  assert VP.rank()==6 and D0.rank()==3 and a0.row_join(b0).rank()==2
  res=dict(state='affine_individual_separation',p0=list(map(str,p0)))
 extra=polys(list(S)+list(F)+list(A)+list(B)+list(VP)+list(N)+list(JP)+list(JX)+list(p0)+list(D0)+list(K)+g,t)if t else []
 res['guard']=list(map(sp.factor,list(extra)+g))
 return res
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));R=[]
 for k,((j,c,H),d) in enumerate(zip(iter_cases(),D)):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   U=UV[0] if len(UV)==1 else UV[0]+t*UV[1]
   ret=check(W,U,c,shape(KS.index((k,h))),t if len(UV)>1 else None)if d0['generic_rank']==5 else dict(state='not-rank-five',guard=[])
   roots={sp.Rational(x)for x,r in d0['exceptional']if x!='inf'}
   for g in ret['guard']:
    n,den=sp.fraction(sp.factor(g))
    for pol in [n,den]:
     assert pol!=0
     if t in pol.free_symbols:roots|=set(sp.solve(pol,t))
   E=[]
   if len(UV)>1:
    for root in sorted(roots)+['inf']:
     u=UV[1]if root=='inf'else U.subs(t,root)
     rho=hook(W,u,c)[0].rank()
     if rho==5:E.append(dict(root=str(root),out=check(W,u,c)))
   if ret['state']!='not-rank-five' or E:
    print(c,h,ret,E,flush=True)
    R.append(dict(c=c,line=h,generic=ret,exceptions=E))
 with open('FMM-A1918-hook-rank-five-all-certified-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
