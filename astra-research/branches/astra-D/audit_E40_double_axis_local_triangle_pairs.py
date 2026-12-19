"""Different phase-pair span ranks of odd LITA local all-selected triples."""
from itertools import product,combinations
from fractions import Fraction as F
from collections import defaultdict
import json

def pair_rank(C):
 E={};N=[]
 for i,D in enumerate(C):
    R={k:F(v)for k,v in D.items()if v};W={i:F(1)}
    while R:
       q=min(R);c=R[q]
       if q not in E:
          E[q]=({j:v/c for j,v in R.items()},{j:v/c for j,v in W.items()});break
       for Q,V in zip((R,W),E[q]):
          for j,v in V.items():
             z=Q.get(j,0)-c*v
             if z:Q[j]=z
             else:Q.pop(j,None)
    else:N.append(W)
 return len(E),N

def term(k,V,s,a,comp):
 i,j,l=V
 if k=='cube':
    Q=[(1,3*s,u,v)for u,v in ((i,j),(j,l),(l,i))]
 elif k=='tri':
    i,j,l=V[(-a)%3:]+V[:(-a)%3];Q=[(1,2-s,j,l),(1,1+s,l,i),(-1,3*s,i,j)]
 else:raise ValueError(k)
 d=defaultdict(int)
 for e,c,u,v in Q:
    if a==2 and s:e=-e
    if comp[a] and c%2:e=-e
    d[u,v,c//2 if comp[a] else c]+=e
 return {k:v for k,v in d.items()if v}

def run():
 L=[];R=[]
 for V in ((0,1,2),(0,2,1)):
    K=[('cube',V,s)for s in (0,1)]+[('tri',V[i:]+V[:i],s)for i in range(3)for s in (0,1)]
    L.extend(K)
 for mask in ((0,0,1),(1,0,1),(1,1,1)):
    Z=[[term(*k,a,mask)for a in range(3)]for k in L]
    for a,b in combinations(range(3),2):
     for i,j in [(0,8),(8,16),(0,16)]:
      C=[{(x,y):u*v for (x,u),(y,v) in product(S[a].items(),S[b].items())}for S in Z[i:j]]
      r,F0=pair_rank(C);rows=len(set().union(*C))
      Q=dict(mask=mask,pair=(a,b),terms=(i,j),rows=rows,rank=r,relations=[[(L[i+k],str(v))for k,v in sorted(W.items())]for W in F0]);R.append(Q)
      print({k:v for k,v in Q.items()if k!='relations'},flush=True)
 with open('audit_E40_double_axis_local_triangle_pairs_result.json','w') as f:json.dump(R,f,indent=2);f.write('\n')
if __name__=='__main__':run()
