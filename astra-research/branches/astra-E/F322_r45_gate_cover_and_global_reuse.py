"""Reorder exact linear sums to reuse previously compiled global gates."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
import os,sys
import F319_r45_executable_shared_signed_DAG as M
from F321_r45_exact_semantic_reuse_signed_DAG import Value

class Cover(Value):
 def signkey(self,x,y):
    if abs(x)>abs(y):x,y=y,x
    s=1 if x>0 else -1
    return ('a',s*x,s*y),s
 def combine(self,V,pairs=None):
    U=[a.i for a in V if a.i]
    if not U:return M.Atom(self,0)
    if len(U)==1:return M.Atom(self,U[0])
    S=Counter(U);Z=[]
    for i,w in S.items():Z.extend([i]*max(0,w-S.get(-i,0)))
    if not Z:return M.Atom(self,0)
    while len(Z)>1:
       if len(Z)<=25:
          X=None;best=-1
          for i,j in combinations(range(len(Z)),2):
             a,b=Z[i],Z[j]
             if a==-b:
                X=(i,j);break
             K,s=self.signkey(a,b)
             if K in self.cache:
                X=(i,j);break
             sv=(pairs.get(K,0)if pairs is not None else 0)
             if sv>best:
                X=(i,j);best=sv
          i,j=X
       else:i,j=0,1
       b=Z.pop(j);a=Z[i];Z[i]=self.add(a,b)
       if not Z[i]:Z.pop(i)
       if not Z:break
    return M.Atom(self,Z[0]if Z else 0)
 def many(self,V):
    P=Counter()
    for Z in V:
       if len(Z)>24:continue
       K={self.signkey(a.i,b.i)[0]for a,b in combinations(Z,2)if a.i and b.i and a.i!=-b.i}
       P.update(K)
    for Z in V:yield self.combine(Z,P)

def direct(T,V):
    H=V[0].G;Y=list(V)
    for i,j,s in T['helpers']:Y.append(Y[i]+s*Y[j])
    U=list(H.many([[Y[i]*w for i,w in S]for S in T['final']]))
    return [U[i]*w for i,w in T['aliases']]
def back(T,V):
    H=V[0].G;D0=[[]for _ in T['final']];B=[[]for _ in range(T['source_inputs']+len(T['helpers']))]
    for v,(j,w)in zip(V,T['aliases'],strict=True):D0[j].append(v*w)
    for v,R in zip(H.many(D0),T['final'],strict=True):
       for i,w in R:B[i].append(v*w)
    for i,(a,b,w) in reversed(list(enumerate(T['helpers'],T['source_inputs']))):
       u=H.combine(B[i]);B[a].append(u);B[b].append(w*u)
    return list(H.many(B[:T['source_inputs']]))
def row(T,V):
    A=[(i,F(w))for i,w in T['atoms']];H=V[0].G
    if not T['transposed']:return direct(T['tape'],[V[i]*w for i,w in A])
    Y=back(T['tape'],V);Z=[[]for _ in range(T['outputs'])]
    for (i,w),z in zip(A,Y,strict=True):Z[i].append(z*w)
    return list(H.many(Z))
def simple(T,V):return back(T,V)if T['transposed']else direct(T,V)
def stencil(S,X,G):return list(G.many([[X[i]*w for i,w in sorted(U)]for U in S]))

if __name__=='__main__':
    os.environ['FMM_DAG_PREFIX']='F322';M.Machine=Cover;M.run_row=row;M.simple=simple;M.evalrows=stencil;M.run(int(sys.argv[1]))
