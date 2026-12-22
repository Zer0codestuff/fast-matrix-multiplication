"""Coupled two-side capacities in the canonical 2+1+1 hook."""
from fmm_a1914_hook_rank_five_canonical import *
from fmm_a1908_hook_rank_seven_symbolic import eval_quad
def test(W,U,c,T):
 F,Q,S,P=hook(W,U,c);assert F.rank()==5
 B=sp.Matrix.hstack(*sum(T,[]))
 AA=annih(S)
 q=sp.symbols('p:4')
 Z=mx(P,B*sp.Matrix(q))
 u=sp.Matrix(list(U)).T;c=sp.Matrix(c)
 corner=u*Z*c
 PP=sp.Matrix.hstack(*T[0]);XX=T[1][0];YY=T[2][0]
 if (u*mx(P,XX)*c)[0]!=0: XX,YY=YY,XX
 p=[mx(P,z)for z in PP.columnspace()];x=mx(P,XX);y=mx(P,YY)
 ry=(u*y*c)[0]
 assert ry!=0 and all(u*Z==sp.zeros(1,4)for Z in p)and x*c==sp.zeros(6,1)
 rv=lambda T:sp.Matrix(list(T))
 VP=sp.Matrix.hstack(*[AA*rv((Z*c)*v.T)for Z in p for v in c.T.nullspace()])
 VX=sp.Matrix.hstack(*[AA*rv(z*(u*x))for z in u.nullspace()])
 JP=sp.Matrix.hstack(*[AA*rv(ry*Z-(Z*c)*(u*y))for Z in p])
 JX=AA*rv(ry*x-(y*c)*(u*x))
 JpV=annih(VP)*JP;JxV=annih(VX)*JP
 out=dict(rhs_needs_P=JpV.rank(),x_residual_nonzero=annih(VX).row_join(sp.zeros(annih(VX).rows,0)).rows>0 and any((annih(VX)*JX).applyfunc(sp.factor)),
         x_in_VP=VP.row_join(JX).rank()==VP.rank(),x_indep_from_P=VP.row_join(JP).row_join(JX).rank()>VP.row_join(JP).rank(),
         x_not_in_P_plus_VX=VX.row_join(JP).row_join(JX).rank()>VX.row_join(JP).rank(),
         P_only_in_VP=[list(v)for v in JpV.nullspace()],
         P_only_in_VX=[list(v)for v in JxV.nullspace()],
         common_x_line_parallel=annih(VP.row_join(JP)).col_join(annih(VX.row_join(JX))).rank()==annih(VP.row_join(JP)).col_join(annih(VX.row_join(JX))).col_join(annih(VX)).rank())
 return out
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));R=[]
 for k,((j,c,H),d) in enumerate(zip(iter_cases(),D)):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if d0['generic_rank'] !=5:continue
   U=UV[0] if len(UV)==1 else UV[0]+t*UV[1]
   X=test(W,U,c,shape(KS.index((k,h))))
   print(c,h,X,flush=True)
   R.append(dict(c=c,line=h,out=X))
 with open('FMM-A1915-hook-rank-five-joined-capacities-v2-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
