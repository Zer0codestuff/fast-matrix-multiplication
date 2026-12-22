"""Finite line/point rank-six proof witnesses with explicit specialization."""
from fmm_a1908_hook_rank_seven_symbolic import *
def case(W,u,c,t=None):
 F,Q,S,P=hook(W,u,c);assert F.rank()==6
 K=[canonmat(v).applyfunc(sp.factor)for v in F.nullspace()]
 T=sp.Matrix.hstack(*K); V=sp.Matrix.hstack(*T.columnspace())
 if V.cols!=3:return dict(state='not-three',dim=V.cols,guard=[])
 u=sp.Matrix(list(u)).T;c=sp.Matrix(c)
 basis=[mx(P,v)for v in V.columnspace()]
 cols=sp.Matrix.hstack(*[B*c for B in basis]);rows=sp.Matrix.vstack(*[u*B for B in basis]).T
 if any((u*cols).applyfunc(sp.factor)):return dict(state='nonzero-corner',guard=[])
 r=rows.nullspace();s=cols.nullspace()
 if sorted([len(r),len(s)])!=[1,2]:return dict(state='unbalanced-zero-corners',dimensions=[len(r),len(s)],guard=[])
 i=next(i for i in range(6)if u[i]);br=sp.eye(6)[:,i]/u[i]
 cr=next(sp.eye(4)[i,:]/c[i]for i in range(4)if c[i])
 rb=[mx(basis,z) for z in r];sb=[mx(basis,z) for z in s]
 rd=[A-(A*c)*cr for A in rb];sd=[A-br*(u*A)for A in sb]
 rl=[(A*c)*rr.T for A in rb for rr in c.T.nullspace()]
 sl=[bb*(u*A)for A in sb for bb in u.nullspace()]
 rv=lambda T:sp.Matrix(list(T))
 BA=sp.Matrix.hstack(S,*[rv(A)for A in rl]);CA=sp.Matrix.hstack(S,*[rv(A)for A in sl])
 RB=sp.Matrix.hstack(*map(rv,rd));CB=sp.Matrix.hstack(*map(rv,sd))
 # Necessarily the same nonzero residue line serves two directions from the
 # 2-branch and one from the 1-branch. Detect any linear separator witnessing
 # that a nonzero residue is necessary for each branch but impossible jointly.
 for v,A,w,B in [(RB,BA,CB,CA),(CB,CA,RB,BA)]:
  AW=annih(A)
  XA=(AW*v).applyfunc(sp.factor)
  if not any(XA):continue
  TX=annih(A.row_join(B).row_join(v))
  XB=(TX*w).applyfunc(sp.factor)
  if not any(XB):continue
  i0,j0=next((i,j)for i,j in it.product(range(XA.rows),range(XA.cols))if XA[i,j])
  i1,j1=next((i,j)for i,j in it.product(range(XB.rows),range(XB.cols))if XB[i,j])
  L1,L2=AW[i0,:],TX[i1,:]
  assert (L1*A).applyfunc(sp.factor)==sp.zeros(1,A.cols)
  assert (L2*(A.row_join(B).row_join(v))).applyfunc(sp.factor)==sp.zeros(1,A.cols+B.cols+v.cols)
  g=[XA[i0,j0],XB[i1,j1],u[i]]
  _,pp=V.T.rref(simplify=True);g.append(V[list(pp),:].det().factor())
  for K0 in [rows,cols]:
   _,p0=K0.rref(simplify=True);_,r0=K0[:,list(p0)].T.rref(simplify=True)
   g.append(K0.extract(list(r0),list(p0)).det().factor())
  extra=polys(list(F)+list(S)+list(V)+list(BA)+list(CA)+list(RB)+list(CB)+list(L1)+list(L2)+g,t)if t else []
  extra=list(extra)+g
  return dict(state='linear_separator',witness=[str(g[0]),str(g[1])],guard=list(map(sp.factor,extra)))
 if t is None:
  H0=sp.Matrix.vstack(annih(BA.row_join(RB)),annih(CA.row_join(CB))).nullspace()
  H=sp.Matrix.hstack(*H0)if H0 else sp.zeros(24,0)
  rr=[BA.rank(),BA.row_join(RB).rank(),BA.row_join(H).rank()]
  ss=[CA.rank(),CA.row_join(CB).rank(),CA.row_join(H).rank()]
  if any(k[0]<k[1] and k[0]==k[2]for k in [rr,ss]):
   return dict(state='common_line_parallel',ranks=[rr,ss],intersection=H.cols,guard=[])
 return dict(state='open',guard=[])
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));R=[]
 for (j,c,H),d in zip(iter_cases(),D):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if len(UV)==1:continue
   U=UV[0]+t*UV[1];ret=case(W,U,c,t)if d0['generic_rank']==6 else dict(state='not-rank-six',guard=[])
   roots={sp.Rational(x)for x,r in d0['exceptional']if x!='inf'}
   for g in ret['guard']:
    n,den=sp.fraction(sp.factor(g))
    for pol in [n,den]:
     assert pol!=0
     if t in pol.free_symbols:roots|=set(sp.solve(pol,t))
   E=[]
   for root in sorted(roots)+['inf']:
    u=UV[1]if root=='inf'else U.subs(t,root)
    rho=hook(W,u,c)[0].rank()
    if rho==6:E.append(dict(root=str(root),out=case(W,u,c)))
   if ret['state']!='not-rank-six' or E:
    print(c,h,ret,E,flush=True)
    R.append(dict(c=c,line=h,generic=ret,exceptions=E))
 with open('FMM-A1912-hook-rank-six-all-certified-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
