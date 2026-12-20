"""Find already compiled signed sums even when their parse trees differ."""
from collections import Counter
from itertools import combinations
from flint import fmpq
import os,sys
import F319_r45_executable_shared_signed_DAG as M
from F321_r45_exact_semantic_reuse_signed_DAG import P
from F322_r45_gate_cover_and_global_reuse import Cover,row,simple,stencil
class Subsum(Cover):
 def test(self,U,key):
    z=min(key,-key%P);W=self.val.get(z)
    if not W:return None
    s=1 if key==z else -1
    V={}
    for i in U:
       for j,w in self.expansion(i).items():
          w+=V.get(j,0)
          if w:V[j]=w
          else:V.pop(j,None)
    for i in W:
       if V==self.expansion(s*i):return s*i
    return None
 def combine(self,V,pairs=None):
    U=[a.i for a in V if a.i]
    if not U:return M.Atom(self,0)
    if len(U)==1:return M.Atom(self,U[0])
    S=Counter(U);Z=[]
    for i,w in S.items():Z.extend([i]*max(0,w-S.get(-i,0)))
    if not Z:return M.Atom(self,0)
    while len(Z)>1:
       J=[self.residue(i)for i in Z];h=sum(J)%P
       u=self.test(Z,h)
       if u is not None:
          self.exact_new[self.stage,'complete-sum']+=1
          return M.Atom(self,u)
       if 3<=len(Z)<=24:
          for i,w in enumerate(J):
             v=self.test(Z[:i]+Z[i+1:],(h-w)%P)
             if v is not None:
                self.exact_new[self.stage,'all-but-one']+=1
                return M.Atom(self,self.add(Z[i],v))
       i,j=0,1
       if len(Z)<=25:
          X=None;best=-1
          for i,j in combinations(range(len(Z)),2):
             a,b=Z[i],Z[j]
             if a==-b:
                X=(i,j);break
             K,s=self.signkey(a,b)
             if K in self.cache:
                X=(i,j);break
             v=self.test((a,b),(J[i]+J[j])%P)
             if v is not None:
                self.cache[K]=s*v;X=(i,j);break
             sv=(pairs.get(K,0)if pairs is not None else 0)
             if sv>best:
                X=(i,j);best=sv
          i,j=X
       b=Z.pop(j);a=Z[i];Z[i]=self.add(a,b)
       if not Z[i]:Z.pop(i)
       if not Z:break
    return M.Atom(self,Z[0]if Z else 0)
if __name__=='__main__':
    os.environ.setdefault('FMM_DAG_PREFIX','F323');M.Machine=Subsum;M.run_row=row;M.simple=simple;M.evalrows=stencil;M.run(int(sys.argv[1]))
