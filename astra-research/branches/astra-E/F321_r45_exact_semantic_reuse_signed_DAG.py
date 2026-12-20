"""Global value-based signed CSE across a complete F145 tensor circuit.
Residue fingerprints index potential aliases; every accepted alias has a Q replay.
"""
from functools import lru_cache
from collections import defaultdict,Counter
from flint import fmpq
from random import Random
import sys,os
import F319_r45_executable_shared_signed_DAG as M
P=(1<<61)-1
class Value(M.Machine):
 def __init__(self,n,mode):
    super().__init__(n,mode);r=Random(3218+mode);self.sigs=[0]+[r.randrange(1,P)for i in range(n)]
    self.val=defaultdict(list)
    for i,w in enumerate(self.sigs):
       z=min(w,-w%P);self.val[z].append(i if z==w else -i)
    self.exact_new=Counter()
 def residue(self,i):return self.sigs[i]if i>=0 else -self.sigs[-i]%P
 @lru_cache(maxsize=16000)
 def expansion(self,i):
    if i<0:return {j:-w for j,w in self.expansion(-i).items()}
    if not i:return {}
    if i<=self.n:return {i:fmpq(1)}
    k,a,b=self.N[i];return self.value(self.expansion(a),k,b)
 def value(self,U,k,b):
    if k=='s':
       w=fmpq(str(b));return {j:v*w for j,v in U.items()if v*w}
    Z=U.copy()
    for j,w in self.expansion(b).items():
       w+=Z.get(j,0)
       if w:Z[j]=w
       else:Z.pop(j,None)
    return Z
 def node(self,key):
    ix=self.cache.get(key)
    if ix is not None:return ix
    k,a,b=key
    if k=='a':v=(self.residue(a)+self.residue(b))%P
    else:v=self.residue(a)*(b.numerator%P)*pow(b.denominator,-1,P)%P
    z=min(v,-v%P);s=1 if z==v else -1
    if z in self.val:
       V=self.value(self.expansion(a),k,b)
       for i in self.val[z]:
           if V==self.expansion(s*i):
              self.cache[key]=s*i;self.exact_new[self.stage,k]+=1
              return s*i
    ix=super().node(key);assert ix==len(self.sigs)
    self.sigs.append(v);self.val[z].append(s*ix);return ix
 def output(self,Y):
    V=super().output(Y);V['exact_semantic_aliases']=[(k,v)for k,v in sorted(self.exact_new.items())]
    self.expansion.cache_clear()
    return V
if __name__=='__main__':
    os.environ['FMM_DAG_PREFIX']='F321';M.Machine=Value;M.run(int(sys.argv[1]))
