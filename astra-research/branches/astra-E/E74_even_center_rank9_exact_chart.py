"""Exact 9-product center candidate with two m-bearing paired cycles."""
from pathlib import Path
from fractions import Fraction as F
from sympy import Matrix,expand,groebner,symbols,solve
from itertools import product
from time import perf_counter
import sys,json
p=Path(__file__).resolve().parent
def run(n):
 tm=perf_counter();t=n//2-2;h=F(t+1,t+2);kap=1+1/h;cc=-(h-1/kap)/kap
 E=[Matrix([int(i==j)for i in range(5)])for j in range(5)];x,y,z,P,Q=E
 d=x-y;b=kap*(x+y)+2*z;A0=cc*(P+Q)
 def cyc(V):
    return Matrix([sum(V[s][i]*V[(s+1)%3][j]*V[(s+2)%3][k]for s in range(3))for i,j,k in product(range(5),repeat=3)])
 T0=cyc((P,x,x+h*z))+cyc((Q,y+h*z,y))
 H=Matrix.hstack(*(cyc((q,d,b))for q in E),*(cyc((q,b,d))for q in E))
 U=Matrix.hstack(*H.T.nullspace()).transpose()
 a0,a1,b0,b1,c0,c1=R=symbols('a0 a1 b0 b1 c0 c1')
 C=cyc((A0+a0*d+a1*b,z+b0*d+b1*b,z+c0*d+c1*b))
 V=sorted(set(expand(x)for x in U*(T0-C))-{0},key=str)
 print('linear nuisance rank',H.rank(),'quotient polys',len(V),'time',perf_counter()-tm,flush=True)
 O=groebner(V,*R);print('basis',O,flush=True)
 ans=solve(list(O),R,dict=True);print('solutions',ans,'time',perf_counter()-tm,flush=True)
 out=dict(N=n,h=str(h),quotient_relation_count=len(V),groebner=[str(x)for x in O],solutions=[{str(k):str(v)for k,v in x.items()}for x in ans],seconds=perf_counter()-tm)
 for q in ans[:5]:
    e={j:q.get(j,0)for j in R};e={j:v.subs(e)if hasattr(v,'subs')else v for j,v in e.items()}
    if any(v.free_symbols for v in e.values()if hasattr(v,'free_symbols')):continue
    V=(T0-C.subs(e)).applyfunc(expand);F0,G=H.gauss_jordan_solve(V);F0=F0.xreplace({x:0 for x in G});assert H*F0==V
    out['reconstruction']=dict(section={str(j):str(v)for j,v in e.items()},a=[str(v)for v in F0[:5]],b=[str(v)for v in F0[5:]])
    break
 (p/f'E74-even-center-rank9-two-m-cycles-n{n}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
