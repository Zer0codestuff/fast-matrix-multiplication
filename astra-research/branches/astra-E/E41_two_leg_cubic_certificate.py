"""Formally certify the second oriented cubic pivot after E38's edge update."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from sympy import Matrix
import json
from E39_odd_multiaxis_triangle_exact_reduction import parts,View,Form,U,dirs
p=Path(__file__).resolve().parent
def free(self,b,i,j):
 a,c=divmod(b,2);h=(self.j+1)%3 in self.mask
 return Form({12*a+2*dirs.index((i,j))+(0 if h else c):(-1 if h and c else 1)})
View.entry=free;U._sum=lambda A:sum(A,Form())
def check_pair(T,k):
 H=defaultdict(F);u,v=(k+1)%3,(k+2)%3
 for g,c,U0 in T:
    for (i,s),(j,t) in product(U0[u].items(),U0[v].items()):H[i,j]+=c*s*t
 return len(H),sum(bool(w) for w in H.values())
def run():
 J=json.load(open(p/'E38-odd-multishear-cubic-pair-identity.json'));D=[]
 for R in J:
    X=[((k,tuple(v),r),w,parts((k,tuple(v),r),(0,1))) for (k,v,r),w in R['terms'] if k!='edge']
    before,bad=check_pair(X,1);assert not bad
    s0=defaultdict(F)
    for k,w,U0 in X:
      assert w*w==1
      for i,s in U0[2].items():s0[i]+=s
    assert not any(s0.values())
    counts=[]
    for tp,wp,(Ap,Bp,Cp) in X:
      Y=[]
      for t,w,(A,B,C) in X:
        if t==tp:continue
        Y.append((t,w,(A-F(w,wp)*Ap,B,C)))
      a,b=check_pair(Y,1);assert not b
      counts.append(dict(first_pivot=tp,remaining_relation=[[t,w] for t,w,U0 in Y],rows=a))
    D.append(dict(orientation=R['orientation'],before_rows=before,after=counts,unweighted_C_sum_zero=True))
 (p/'E41-odd-double-shear-two-mode-cubic-identity.json').write_text(json.dumps(D,indent=2)+'\n')
 print([(x['orientation'],x['before_rows'],len(x['after'])) for x in D],flush=True)
if __name__=='__main__':run()
