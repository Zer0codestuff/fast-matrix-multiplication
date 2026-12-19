"""Look beyond E's pure-triangle pair drops: 40-tag two-axis palette and B arc separability."""
from itertools import product,combinations,permutations
from collections import defaultdict
from fractions import Fraction as F
import json,sys
from pathlib import Path
from audit_E40_double_axis_local_triangle_pairs import pair_rank

def add(*f):
 Q=defaultdict(F)
 for D in f:
    for k,v in D.items():Q[k]+=v
 return {k:v for k,v in Q.items()if v}
def mul(P,k):return {j:v*k for j,v in P.items()if v*k}
def sm(a,b):return add(a,mul(b,-1))
def variable(*k):return {k:F(1)}
def ent(a,c,i,j,separate=True):
 if i==j:
  if c in (0,3):return variable(a,'G')
  if a==0 and (i<S or c==2 and i<S):return mul(variable(a,'G'),-1)
  if a==2 and i<S:return mul(variable(a,'G'),-1)
  return variable(a,'diagonal',c,i)
 if a==0:
  if c<2 and (c==0 or j<S):
   z=(add(variable(a,'anchor-out',0,i),variable(a,'anchor-in',0,j))
      if i<S else variable(a,'arc',i,j,0))
   return mul(z,-1 if c==1 else 1)
  if c>=2 and (i<S or j<S):
   return mul(variable(a,'arc',i,j,3),-1 if c==2 else 1)
 if a==2 and j<S:
  return mul(variable(a,'arc',i,j,c//2),-1 if c%2 else 1)
 if a==1 and i<S and c in (0,3):
  return add(variable(a,'anchor-out',c,i),variable(a,'anchor-in',c,j))
 return variable(a,'arc',i,j,c)
def scalar(g,a,separate):
 k,V,s=g
 Y=lambda c,i,j:ent(a,c,i,j,separate)
 G=variable(a,'G')
 if k=='cube':
  i,j,l=V;Q=add(Y(3*s,i,j),Y(3*s,j,l),Y(3*s,l,i))
 elif k=='tri':
  i,j,l=V[(-a)%3:]+V[:(-a)%3]
  Q=add(Y(2-s,j,l),Y(1+s,l,i),mul(Y(3*s,i,j),-1))
 elif k=='edge':
  i,j=V
  p,q,r,t=(Y(z,i,j)for z in range(4));pp,qp,rp,tp=(Y(z,j,i)for z in range(4))
  ui=add(Y(1,i,i),G);uj=add(Y(1,j,j),G);li=add(Y(2,i,i),G);lj=add(Y(2,j,j),G);pi=add(q,rp,mul(G,-1))
  def half(z):return mul(add(variable(a,'rowsum',z,j),variable(a,'colsum',z,i)),F(1,2))
  R=((mul(add(r,t),-1),add(q,t),mul(add(tp,G,mul(half(3),-1)),2)),
     (add(r,t,li),pi,add(qp,tp,p,r,lj,ui)),
     (add(p,r),mul(add(pp,G,mul(half(0),-1)),2),add(p,q)),
     (mul(add(p,r,lj),-1),add(pp,qp,r,t,li,uj),pi))
  return R[s//3][(a+s)%3]
 else:raise ValueError(g)
 return mul(Q,-1 if a==2 and s else 1)
def tag(g):return g[0],tuple(g[1]),g[2]

def pairmaps(T,i,j,Z):
 return [{(x,y):u*v for (x,u),(y,v) in product(T[k][i].items(),T[k][j].items())}for k in Z]
def subst(T,relations,axis):
 for p,R in relations:
  for i,q in R.items():
   if i!=p:T[i][axis]=add(T[i][axis],mul(T[p][axis],-q/R[p]))
 for p,R in relations:del T[p]
def run():
  formal=json.load(open('../astra-E/E38-odd-multishear-cubic-pair-identity.json'))
  global S
  n,S=map(int,sys.argv[1:3])
  pure=[];families=[];A=[]
  for U in combinations(range(n),3):
   P=[]
   for V in (U,(U[0],U[2],U[1])):
    P += [('cube',V,c)for c in(0,1)]+[('tri',V[i:]+V[:i],c)for i in range(3)for c in(0,1)]
   if max(U)<S:families.append(P)
   pure.extend(P)
   def move(x):
    k,V,s=x;return k,tuple(U[j]for j in V),s
   if max(U)<S:A.extend((move(q['pivot']),{move(k):F(v)for k,v in q['terms']})for q in formal)
  tags=pure+[('edge',a,s)for a in permutations(range(n),2)for s in range(12)]
  out=[]
  for separate in ((False,True) if n==3 else (True,)):
   T={k:[scalar(k,i,separate)for i in range(3)]for k in tags}
   drop=[k for k,t in T.items()if not all(t)];T={k:t for k,t in T.items()if all(t)};print('structural zeros',len(drop),flush=True)
   for p,R in A:
    P,N=pair_rank(pairmaps(T,1,2,list(R)));assert P==len(R)-1
    assert 13==P
   subst(T,A,0)
   B=[]
   for group in families:
    PP=[k for k in group if k in T];rank0,null=pair_rank(pairmaps(T,0,2,PP));assert rank0==12 and len(null)==2
    for w in null:
      p=max(w);B.append((PP[p],{PP[k]:v for k,v in w.items()}))
   assert {p for p,w in B} and all(len(set(w)&{p for p,w in B})==1 for p,w in B)
   subst(T,B,1)
   N=list(T)
   for i,j in combinations(range(3),2):
     r,Q=pair_rank(pairmaps(T,i,j,N))
     d=dict(labels=n,selected=S,B_color_03_separable=separate,pair=(i,j),terms=len(N),rank=r,relation_supports=[[(N[k],str(v))for k,v in W.items()]for W in Q]);out.append(d)
     print({k:v for k,v in d.items()if k!='relation_supports'},flush=True)
   out.append(dict(B_color_03_separable=separate,second_elimination=[(p,[(k,str(q))for k,q in w.items()])for p,w in B]))
  Path(f'audit_E40_post_cubic_extended_palette_{n}_{S}_result.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
