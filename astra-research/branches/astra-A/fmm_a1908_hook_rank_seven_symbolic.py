"""Parametric rank-7 boundary certificates with explicit exception factors."""
from fmm_a1907_hook_line_quadratic_ranks import *
from fmm_a1903_hook_kernel_commuting import canonmat
def eval_quad(F,q):return F*sp.Matrix([q[i]*q[j]for i in range(4)for j in range(i,4)])
def compute(W,u,c,t=None):
 F,Q,S,P=hook(W,u,c);assert F.rank()==7
 A0=annih(S)
 K=[canonmat(v).applyfunc(sp.factor)for v in F.nullspace()]
 assert len(K)==3 and all(X.rank()==1 for X in K)
 vv=[next(X[:,j] for j in range(4)if any(X[:,j]))for X in K]
 VV=sp.Matrix.hstack(*vv);assert VV.rank()==3
 u=sp.Matrix(list(u)).T;c=sp.Matrix(c)
 rv=lambda T:sp.Matrix(list(T))
 affine=[];lights=[]
 for q in vv:
  M=mx(P,q);b=M*c;r=u*M;a=(u*M*c)[0]
  if a:
   D=b*r/a;V=sp.zeros(A0.rows,0);lights.append(a)
  elif any(b) and not any(r):
   w=next(sp.eye(4)[i,:]/c[i]for i in range(4)if c[i])
   D=b*w;V=sp.Matrix.hstack(*[A0*rv(b*z.T)for z in c.T.nullspace()])
  elif any(r) and not any(b):
   i=next(i for i in range(6)if u[i]);z=sp.eye(6)[:,i]/u[i];lights.append(u[i])
   D=z*r;V=sp.Matrix.hstack(*[A0*rv(z0*r)for z0 in u.nullspace()])
  else:
   return dict(state='nonliftable_forced',guard=[sp.factor(a)for a in [*b,*r]if a])
  affine.append((A0*rv(M-D),V))
 # Direct separation between two nonzero affine residual sets.
 for i,j in it.permutations(range(3),2):
  v,A=affine[i];w,B=affine[j]
  n1=annih(B);n2=annih(B.row_join(w).row_join(A))
  w1=(n1*w).applyfunc(sp.factor);v2=(n2*v).applyfunc(sp.factor)
  if not any(w1)or not any(v2):continue
  l1=next(n1[k,:]for k in range(n1.rows)if w1[k]!=0)
  l2=next(n2[k,:]for k in range(n2.rows)if v2[k]!=0)
  assert (l1*B).applyfunc(sp.factor)==sp.zeros(1,B.cols)
  assert (l2*B).applyfunc(sp.factor)==sp.zeros(1,B.cols)and (l2*A).applyfunc(sp.factor)==sp.zeros(1,A.cols)and (l2*w).applyfunc(sp.factor)==sp.zeros(1,1)
  g=[sp.factor((l1*w)[0]),sp.factor((l2*v)[0])]
  extra=polys(list(S)+list(F)+list(A0)+list(VV)+list(l1)+list(l2)+list(v)+list(w)+list(A)+list(B)+g+lights,t) if t else set()
  out=list(extra)+g+lights
  return dict(state='separator',pair=[i,j],guard=[sp.factor(a)for a in out])
 # Otherwise only one affine residual constraint active, or no pairwise separator.
 h=sp.symbols('p:3')
 v4=next(q for q in sp.eye(4).columnspace()if VV.row_join(q).rank()==4)
 q=VV*sp.Matrix(h)+v4
 guard=[]
 for i,(v,A)in enumerate(affine):
  N=annih(A)
  NV=(N*v).applyfunc(sp.factor)
  if not any(NV):continue
  n0=next(N[k,:]for k in range(N.rows)if NV[k]!=0)
  J=annih(A.row_join(v));C=J*eval_quad(F,q)
  G=sp.groebner(list(C),*h,domain=sp.QQ.frac_field(t)if t else sp.QQ)
  # For generic charts we require an explicit constant *linear combination*.
  # A nonzero constant coefficient in the span of E's polynomials is a
  # readily checked certificate; don't trust a specialization of GB=[1].
  mons=sorted({m for f in C for m,b in sp.Poly(f,*h).terms() if b})
  D=sp.Matrix([[sp.Poly(f,*h).coeff_monomial(m)for m in mons]for f in C])
  if (0,0,0)not in mons:continue
  z0=sp.eye(len(mons))[:,mons.index((0,0,0))]
  if D.T.row_join(z0).rank()!=D.T.rank():continue
  cof,free=D.T.gauss_jordan_solve(z0)
  cof=cof.subs(dict.fromkeys(free,0)).applyfunc(sp.factor)
  assert (cof.T*C)[0].expand().cancel()==1
  guard=list(polys(list(F)+list(S)+list(VV)+list(A0)+list(J)+list(D)+list(cof)+list(v)+list(A)+list(N)+list(n0)+[(n0*v)[0]]+lights,t)if t else [])+[(n0*v)[0]]+lights
  return dict(state='impossible_fourth_direct_certificate',affine=i,guard=[sp.factor(a)for a in guard])
 return dict(state='open',guard=[])
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));R=[]
 for (j,c,H),d in zip(iter_cases(),D):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if d0['generic_rank'] !=7:continue
   U=UV[0]+t*UV[1];ret=compute(W,U,c,t);print(c,h,'generic',ret,flush=True)
   rset={sp.Rational(x)for x,r in d0['exceptional']if x!='inf'}
   for g in ret['guard']:
    n,den=sp.fraction(sp.factor(g))
    for pol in [n,den]:
     assert pol!=0
     if t in pol.free_symbols:rset|=set(sp.solve(pol,t))
   E=[]
   for root in sorted(rset)+['inf']:
    u=UV[1]if root=='inf'else U.subs(t,root)
    rho=hook(W,u,c)[0].rank()
    q=compute(W,u,c)if rho==7 else dict(state='lower_rank',guard=[])
    E.append(dict(root=str(root),rank=rho,out=q))
   print('exceptions',E,flush=True)
   R.append(dict(c=c,line=h,certificate=ret,exceptions=E))
 with open('FMM-A1908-hook-rank-seven-symbolic-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
