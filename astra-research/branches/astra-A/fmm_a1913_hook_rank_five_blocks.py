"""Identify the 2+1+1 block structure behind rank-five hook maps."""
from fmm_a1907_hook_line_quadratic_ranks import *
def main():
 t=sp.symbols('t');M=canonical();W=[U.col_join(sp.zeros(3,4))for U in M[0]]+[sp.zeros(3,4).col_join(V)for V in M[1]]
 D=json.load(open('FMM-A1907-hook-line-quadratic-ranks-result.json'));q=sp.symbols('a b c d');m=sp.Matrix([q[i]*q[j]for i in range(4)for j in range(i,4)])
 R=[]
 for (j,c,H),d in zip(iter_cases(),D):
  for h,UV in enumerate(H):
   d0=d['cases'][h]
   if d0['generic_rank'] !=5:continue
   U=UV[0] if len(UV)==1 else UV[0]+t*UV[1]
   F,Q,S,P=hook(W,U,c)
   V=(F*m).applyfunc(sp.factor)
   O=[]
   for i in range(4):
    p=dict.fromkeys(q[:i],0);p[q[i]]=1
    E=sp.groebner(list(V.subs(p)),*q[i+1:],domain=sp.QQ.frac_field(t))if i<3 else [v for v in V.subs(p)if v]
    if list(E)==[1]or (i==3 and E):continue
    for s in sp.solve(list(E),q[i+1:],dict=True):
      Y=sp.Matrix(q).subs(p).subs(s).applyfunc(sp.factor)
      assert (V.subs(dict(zip(q,Y)))).applyfunc(sp.factor)==sp.zeros(F.rows,1)
      O.append(list(map(str,Y)))
   print(c,h,O,flush=True)
   R.append(dict(c=c,line=h,R1=O))
 with open('FMM-A1913-hook-rank-five-blocks-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
