"""Nonbase triple signature joined to its forced P-ray using its *individual* freedom."""
from fmm_a1915_hook_rank_five_joined_capacities import *
def triple(W,U,c,T):
 F,Q,S,P=hook(W,U,c);assert F.rank()==5
 B=sp.Matrix.hstack(*sum(T,[]));assert B.det().factor()!=0
 AA=annih(S)
 u=sp.Matrix(list(U)).T;c=sp.Matrix(c)
 PP=sp.Matrix.hstack(*T[0]);XX=T[1][0];YY=T[2][0]
 if (u*mx(P,XX)*c)[0]!=0: XX,YY=YY,XX
 p=[mx(P,z)for z in PP.columnspace()];x=mx(P,XX);y=mx(P,YY)
 ry=(u*y*c)[0]
 assert ry!=0 and all(u*Z==sp.zeros(1,4)for Z in p)and x*c==sp.zeros(6,1)
 Cv=sp.Matrix.hstack(*c.T.nullspace());D=Cv.cols;assert D==3
 rv=lambda T:sp.Matrix(list(T))
 VP=sp.Matrix.hstack(*[AA*rv((Z*c)*v)for Z in p for v in Cv.T.tolist()]) if False else sp.Matrix.hstack(*[AA*rv((Z*c)*Cv[:,i].T)for Z in p for i in range(D)])
 JP=sp.Matrix.hstack(*[AA*rv(ry*Z-(Z*c)*(u*y))for Z in p])
 JX=AA*rv(ry*x-(y*c)*(u*x))
 JP0=annih(VP)*JP;JX0=annih(VP)*JX
 p0,_=JP0.gauss_jordan_solve(JX0);p0=p0.applyfunc(sp.factor)
 if not any(p0):return dict(state='p0-zero')
 A0=(JX-JP*p0).applyfunc(sp.factor);L0=(AA*rv((mx(p,p0)*c)*(u*x))).applyfunc(sp.factor)
 D0=sp.Matrix.hstack(*[AA*rv((mx(p,p0)*c)*Cv[:,i].T)for i in range(D)])
 assert VP.rank()==6
 assert D0.row_join(A0).rank()==3 and D0.rank()==3
 assert A0.row_join(L0).rank()==2
 assert (annih(VP)*JP).rank()==2
 return dict(state='individual_residue_separation',freedom_rank=VP.rank(),p0=list(map(str,p0)),offset_rank=A0.row_join(L0).rank())

 b,a=sp.symbols('b a')
 # Require p' not parallel p0. Up to nonzero scaling, write it as pb+b*p0.
 pb=next(v for v in sp.eye(2).columnspace()if p0.row_join(v).det()!=0)
 pp=pb+b*p0
 Pdir=sp.Matrix.hstack(*[AA*rv((mx(p,pp)*c)*Cv[:,i].T)for i in range(D)])
 z=sp.symbols('z:3')
 C=(Pdir*sp.Matrix(z)-A0-a*L0).applyfunc(sp.factor)
 V=sp.Matrix.hstack(*[Pdir[:,i]for i in range(3)]+[-L0,A0])
 return dict(state='triple_conditions',freedom_rank=VP.rank(),rank_Pdir=Pdir.rank(),equations=[str(v)for v in C if v!=0],p0=list(map(str,p0)),p_dir=[str(v)for v in pp])
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));R=[]
 for k,((j,c,H),d) in enumerate(zip(iter_cases(),D)):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if d0['generic_rank'] !=5:continue
   U=UV[0] if len(UV)==1 else UV[0]+t*UV[1]
   X=triple(W,U,c,shape(KS.index((k,h))))
   print(c,h,X,flush=True)
   R.append(dict(c=c,line=h,out=X))
 with open('FMM-A1917-hook-rank-five-direct-triple-lifts-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
