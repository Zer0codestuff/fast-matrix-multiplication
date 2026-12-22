"""Exact generic quadratic-map ranks and all exceptional u on the 14 projective lines."""
from fmm_a1906_hook_exact_covector_lines import *
def ray(w,ix=None):
 return tuple(sp.factor(t/next(a for a in w if a))for t in w)
def hook(W,u,c):
 u=sp.Matrix(list(u)).T;c=sp.Matrix(c)
 rv=lambda T:sp.Matrix(list(T))
 Q=sp.Matrix.hstack(*[(T*c).col_join((u*T).T)for T in W])
 N,Qp=Q.rref(simplify=True);assert len(Qp)==4
 S=sp.Matrix.hstack(*[rv(mx(W,v))for v in Q.nullspace()])
 A=annih(S)
 P=[W[i]for i in Qp]
 E=[]
 for i in range(4):
  for j in range(i,4):
   T,Z=P[i],P[j]
   R=(u*T*c)[0]*Z-(T*c)*(u*Z)
   if i!=j:R+=(u*Z*c)[0]*T-(Z*c)*(u*T)
   E.append(rv(R))
 F=(A*sp.Matrix.hstack(*E)).applyfunc(sp.factor)
 return F,Q,S,P
def polys(U,x):
 out=set()
 for p in U:
  a,b=sp.fraction(sp.factor(p))
  for f,k in sp.factor_list(b,x)[1]:out.add(f)
 return out
def main():
 t=sp.symbols('t');M=canonical();W=[A0.col_join(sp.zeros(3,4))for A0 in M[0]]+[sp.zeros(3,4).col_join(B0)for B0 in M[1]]
 E=[]
 for j,c,H in iter_cases():
  D=[]
  for h,UV in enumerate(H):
   U=UV[0] if len(UV)==1 else UV[0]+t*UV[1]
   F,Q,S,P=hook(W,U,c)
   _,p=F.rref(simplify=True);_,r=F[:,list(p)].T.rref(simplify=True)
   minor=sp.factor(F.extract(list(r),list(p)).det())
   err=polys(list(F)+list(S)+[minor],t)
   if t in minor.free_symbols:
    err|={m for m,k in sp.factor_list(sp.fraction(minor)[0],t)[1]}
   qq=[]
   if len(UV)>1:
    for root in sorted(set(sp.solve(sp.prod(list(err)),t)),key=str):
     H0=U.subs(t,root);qq.append([str(root),hook(W,H0,c)[0].rank()])
    qq.append(['inf',hook(W,UV[1],c)[0].rank()])
   out=dict(parameter=[list(map(str,V))for V in UV],generic_rank=len(p),pivot_minor=str(minor),exceptional=qq,exceptional_factorization=list(map(str,sorted(err,key=str))))
   print(c,h,len(p),minor,qq,flush=True)
   D.append(out)
  E.append(dict(c=c,cases=D))
 with open('FMM-A1907-hook-line-quadratic-ranks-result.json','x')as file:json.dump(E,file,indent=2)
if __name__=='__main__':main()
