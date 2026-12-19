"""A rank-dimensional floor for any one-sided split of the 40+15 collapsed pieces, even with arbitrary output-line matching."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections
from fmm_a510_collapsed_rank55_macro_lifting_gap import read_mpl,primitive

def mod(a):return tuple(x%3 for x in a)
def norm(a):
 c=next(x for x in a if x);return mod([c*x for x in a])

def field_planes(W,n):
 P=[x for x in product(range(3),repeat=n)if next((y for y in x if y),0)==1];G={};
 for x in P:
  m=0
  for i,q in enumerate(W):
   if all(sum(y*z for y,z in zip(x,r))%3==0 for r in q):m|=1<<i
  G[x]=m
 w1=min(len(W)-v.bit_count()for v in G.values());w2=len(W);C=collections.Counter();
 for x,y in combinations(P,2):
  p=norm(mod([a+b for a,b in zip(x,y)]));q=norm(mod([a-b for a,b in zip(x,y)]));
  if min(p,q)<y:continue
  w=len(W)-(G[x]&G[y]).bit_count();C[w]+=1;w2=min(w2,w)
 assert sum(C.values())==((3**n-1)*(3**n-3))//48
 return [0,w1,w2],len(P),sorted(C.items())

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();T=read_mpl(a.source);R=[];
 for axis in (0,2):
  U=[[],[]];
  for Q in T:
   v=primitive(Q[axis]);L={j%8 for j,x in enumerate(v)if x};assert L and (max(L)<6 or min(L)>=6);k=int(min(L)>=6);idx=range(6,8)if k else range(6);
   W=[[v[8*i+j]%3 for j in idx]for i in range(3)];assert any(any(w)for w in W);U[k].append(W)
  assert list(map(len,U))==[40,15];A,P,H=field_planes(U[0],6);B,Q,J=field_planes(U[1],2);L=[(i,j)for i,j in product(range(3),repeat=2)if i+j>=2];
  C=[(sum(max(A[i],B[j])for i,j in G),G)for G in product(L,repeat=4)if sum(i for i,j in G)>=6 and sum(j for i,j in G)>=2];w=min(C)[0];
  print('axis',axis,'inner6',A,'inner2',B,'unmatched floor',min(sum(A[i]+B[j]for i,j in G)for cost,G in C),'arbitrary matching floor',w,flush=True)
  R.append(dict(axis=axis,weights_inner6=A,weights_inner2=B,plane_hist_inner6=H,plane_hist_inner2=J,unmatched_lower=min(sum(A[i]+B[j]for i,j in G)for cost,G in C),arbitrary_matching_lower=w,minimum_profiles=[G for n,G in C if n==w]));
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),results=R,scope='The two collapsed summands split the inner axis into disjoint 6+2 spaces with distinct output lines in each. For any one-sided 2-plane E, ranks r,q of its projections have r+q≥2; across a four-plane decomposition Σr≥6 and Σq≥2. Exact prime-three minima of active-line counts at dimensions 0,1,2 give simultaneous lower bounds. Even arbitrary one-to-one matching of output lines between the collapsed summands can save only by replacing each cost sum with its maximum, since private restriction of a paired group still contains each side’s nonzero matrix (not cancellation across disjoint U blocks). Invertible independent gauges of either summand cannot improve this relaxation.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
