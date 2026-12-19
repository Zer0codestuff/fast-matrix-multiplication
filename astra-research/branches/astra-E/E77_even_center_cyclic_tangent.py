"""Exact cyclic tangent and obstruction polynomials for the 10-term center."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,combinations
from pathlib import Path
from sympy import Matrix,expand,groebner,symbols,zeros
import json,sys,time
p=Path(__file__).resolve().parent
def run(N):
 t=N//2-2;h=F(t+1,t+2);kap=1+1/h
 e=[Matrix([int(i==j)for i in range(6)])for j in range(6)];x,y,z,P,Q,m=e
 d=x-y;τ=kap*(x+y)+2*z
 I=[(F(1),[P,x,x+h*z]),(F(1),[Q,y+h*z,y])]
 for a,b in product((-1,1),repeat=2):
    V=m+a*d+b*τ
    I.append((-a*b*F(t**3,8),[V]))
 def tensor(T):
    R=defaultdict(int)
    for w,V in T:
      if len(V)==1:Z=[(V[0],)*3]
      else:Z=[tuple(V[j:]+V[:j])for j in range(3)]
      for W in Z:
       for A in product(*(tuple((j,v)for j,v in enumerate(V)if v)for V in W)):
          i=tuple(j for j,v in A);c=w
          for j,v in A:c*=v
          R[i]+=c
    return {i:x for i,x in R.items() if x}
 inds=[];J=[]
 for k,(w,V)in enumerate(I):
    keep={0:3 if k==0 else 4,1:0 if k==0 else 1}if k in (0,1)else{}
    for r,A in enumerate(V):
       for j,v in enumerate(e):
          if j==keep.get(r):continue
          T=[]
          if len(V)==1:
             T=[(3*w,[v,V[0],V[0]])] # cyclic sum ×w already equals three terms; divide 3 below
             T[0]=(w,T[0][1])
          else:
             W=[*V];W[r]=v;T=[(w,W)]
          J.append(tensor(T));inds.append((k,r,j))
 K=sorted(set().union(*J));M=Matrix([[C.get(v,0)for C in J]for v in K]);S=M.nullspace()
 print('cyclic tangent dimensions',len(inds),M.rank(),len(S),flush=True)
 a=symbols('a:'+str(len(S)));T0=tensor(I);R=[(w,[V.copy()for V in A])for w,A in I]
 Z=sum((u*v for u,v in zip(a,S,strict=True)),zeros(len(inds),1))
 for f,(k,r,j) in zip(Z,inds,strict=True):R[k][1][r][j]+=f
 V=tensor(R);F0=sorted(set(expand(V.get(q,0)-T0.get(q,0))for q in set(V)|set(T0))-{0},key=str)
 print('linear tangent basis',[[(*inds[j],str(v))for j,v in enumerate(x)if v]for x in S],flush=True)
 G=groebner(F0,*a)if a else []
 print('linear tangent-section obstructions',len(F0),G,flush=True)
 O=dict(n=N,jacobian_rank=M.rank(),tangent=len(S),basis=[[[*inds[j],str(v)]for j,v in enumerate(x)if v]for x in S],exact_tangent_linear_section_ideal=[str(x)for x in G])
 (p/f'E77-even-center-cyclic-tangent-n{N}.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
