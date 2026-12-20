"""Defer rational magnitudes through signed adds, reuse the remainder across product legs."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import os,sys,time
import F319_r45_executable_shared_signed_DAG as M
from F322_r45_gate_cover_and_global_reuse import Cover,row,simple,stencil
from F323_r45_exact_global_pooled_subsums import Subsum
class Weighted:
 __slots__=('G','i','w')
 def __init__(self,G,i,w=1):
    if w<0:i,w=-i,-w
    self.G=G;self.i=i if w else 0;self.w=F(w)if i and w else F(1)
 def __mul__(self,w):return Weighted(self.G,self.i,self.w*w)
 __rmul__=__mul__
 def __add__(self,Y):
    if isinstance(Y,Weighted):
       assert self.G is Y.G
       return self.G.combine([self,Y])
    assert Y==0;return self
 __radd__=__add__

class Delay(Subsum):
 def roots(self):return [Weighted(self,i)for i in range(1,self.n+1)]
 def combine(self,V,pairs=None):
    P=defaultdict(list)
    for a in V:
       if a.i:P[a.w].append(M.Atom(self,a.i))
    if not P:return Weighted(self,0)
    if len(P)==1:
       w,U=next(iter(P.items()));a=Subsum.combine(self,U,pairs);return Weighted(self,a.i,w)
    Y=[(w,Subsum.combine(self,U,pairs).i)for w,U in P.items()]
    Y=[(w,a)for w,a in Y if a]
    if not Y:return Weighted(self,0)
    k=min((w for w,a in Y),key=lambda q:(sum(w/q not in (1,2)for w,a in Y),sum(w!=q for w,a in Y),q))
    X=[M.Atom(self,self.mul(a,w/k))for w,a in Y]
    a=Subsum.combine(self,X,pairs);return Weighted(self,a.i,k)
 def many(self,V):
    P=Counter()
    for Z in V:
       if len(Z)>24:continue
       N=defaultdict(list)
       for a in Z:
          if a.i:N[a.w].append(a.i)
       for A in N.values():
          P.update({self.signkey(a,b)[0]for t,a in enumerate(A)for b in A[t+1:]if a!=-b})
    for Z in V:yield self.combine(Z,P)
 def scale_cost(self,a,w):
    if not a or w==1:return (0,0)
    if w==2:return (0,1)if ('a',abs(a),abs(a))not in self.cache else(0,0)
    return (1,0)if ('s',abs(a),w)not in self.cache else(0,0)

def finalise(Z):
    K=[u for g,u in Z];E=[a.w*b.w*c.w for a,b,c in zip(*K,strict=True)];P=Counter(E)
    n=Z[2][0].n
    print('pre-scale histogram',sorted(P.items()),flush=True)
    s=min(set(P)|{F(1)},key=lambda u:(sum(k for w,k in P.items()if w!=u)+(n if u!=1 else 0),sum(k for w,k in P.items()if w/u not in (1,2))+(n if u not in (1,2)else 0),u))
    result=[[]for g,u in Z]
    for g,u in Z:g.stage='term-weight'
    for m,((a,b,c),w)in enumerate(zip(zip(*K,strict=True),E,strict=True)):
       u=(a,b,c);w=w/s
       j=min(range(3),key=lambda j:(sum(u[j].G.scale_cost(u[j].i,w)),u[j].G.scale_cost(u[j].i,w),j))
       for t,v in enumerate(u):
          x=v.G.mul(v.i,w)if j==t else v.i
          result[t].append(M.Atom(v.G,x))
    return [(g,Y)for (g,u),Y in zip(Z,result,strict=True)],str(s)

if __name__=='__main__':
    os.environ['FMM_DAG_PREFIX']='F325';M.Machine=Delay;M.run_row=row;M.simple=simple;M.evalrows=stencil;M.run(int(sys.argv[1]),finalise)
