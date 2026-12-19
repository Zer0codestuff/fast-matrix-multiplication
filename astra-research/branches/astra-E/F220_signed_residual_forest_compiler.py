"""Cancellation-aware exact signed-addition compiler with residual spanning forests."""
from collections import defaultdict,Counter,deque
from itertools import combinations,product
from pathlib import Path
import random,json,time,sys
from F208_local_GL2_arithmetic_deformations import get
from F206_rational_pencil_arithmetic_optimizer import arith
from F175_r45_independent_receiver_atlas import p

def canon(L):
    s=1 if L[0][1]>0 else -1
    return tuple((i,s*int(v))for i,v in L),s
def combine(a,b,s=1):
    Q=dict(a)
    for i,w in b:
       Q[i]=Q.get(i,0)+s*w
       if not Q[i]:del Q[i]
    return tuple(sorted(Q.items()))

def cse(V,n,detail=False):
    G=[dict(T)for T in V];D=[];h=n
    while True:
       Q=defaultdict(list)
       for j,T in enumerate(G):
          for a,b in combinations(sorted(T),2):Q[a,b,T[a]*T[b]].append(j)
       if not Q:break
       z,J=min(Q.items(),key=lambda z:(-len(z[1]),z[0]));a,b,s=z
       if len(J)<2:break
       for j in J:
          x=G[j].pop(a);y=G[j].pop(b);assert x*y==s;G[j][h]=x
       D.append((a,b,s));h+=1
    ans=len(D)+sum(len(T)-1 for T in G)
    return (ans,D,[list(sorted(T.items()))for T in G])if detail else ans

def edges(A):
    V=[]
    for j,L in enumerate(A):
       V.append((len(L)-1,-1,j,1,L))
    for i,j in combinations(range(len(A)),2):
       for s in (1,-1):
          R=combine(A[j],A[i],-s)
          if R and all(abs(x)==1 for k,x in R):V.append((len(R),i,j,s,R))
    return V

def forest(A,E,order):
    Union=list(range(len(A)+1))
    def find(i):
       while Union[i]!=i:Union[i]=Union[Union[i]];i=Union[i]
       return i
    D=defaultdict(list);N0=0
    for j in order:
       cost,a,b,s,R=E[j];u,v=find(a+1),find(b+1)
       if u==v:continue
       Union[u]=v;D[a].append((b,s,R));D[b].append((a,s,tuple((i,-s*w)for i,w in R)));N0+=1
       if N0==len(A):break
    assert N0==len(A)
    out=[None]*len(A);paths=[];Q=deque([-1])
    while Q:
       g=Q.popleft()
       for h,s,R in D[g]:
          if h<0 or out[h] is not None:continue
          out[h]=R;paths.append((h,g,s));Q.append(h)
    assert all(out)
    return out,paths

def run(L,n,cap):
  A=[];C={};alias=[]
  for t in L:
    z,s=canon(t)
    if z not in C:C[z]=len(A);A.append(z)
    alias.append((C[z],s))
  E=edges(A);N=len(A);bl=cse(A,n,True);flat=bl[0]
  best=(bl[0],A,[(i,-1,1)for i in range(N)],0)
  rng=random.Random(74121965)
  for k in range(cap):
    mode=k%8
    if mode==0:order=sorted(range(len(E)),key=lambda i:(E[i][0],rng.random(),i))
    else:
       scale=0.4+mode*0.28
       order=sorted(range(len(E)),key=lambda i:(E[i][0]+rng.random()*scale,i))
    X,path=forest(A,E,order);extra=sum(g>=0 for _,g,_ in path)
    v=cse(X,n)+extra
    if v<best[0]:best=v,X,path,k+1
  v,R,route,seed=best
  v0,H,X=cse(R,n,True);assert v0+sum(g>=0 for _,g,_ in route)==v
  Y=[{i:1}for i in range(n)]
  def eval(L):
     ans=defaultdict(int)
     for g,s in L:
        for i,x in Y[g].items():ans[i]+=x*s
     return {i:x for i,x in ans.items()if x}
  for a,b,s in H:Y.append(eval([(a,1),(b,s)]))
  R0=list(map(eval,X));V0={}
  for i,g,s in route:V0[i]=dict(combine(sorted(R0[i].items()),sorted(V0.get(g,{}).items()),s))
  assert all(dict(R)=={j:s*x for j,x in V0[i].items()} for R,(i,s)in zip(L,alias,strict=True))
  return dict(inputs=n,outputs=len(L),initial=flat,additions=v,chosen_trial=seed,helpers=H,linear_residuals=X,forest=route,aliases=alias)

def apply(Q,inputs):
    Y=list(inputs)
    for i,j,s in Q['helpers']:Y.append(Y[i]+s*Y[j])
    U=[sum(s*Y[i]for i,s in X)for X in Q['linear_residuals']]
    V={}
    for i,j,s in Q['forest']:V[i]=U[i]+s*V.get(j,0)
    return [s*V[j]for j,s in Q['aliases']]

def main(cap,files):
  out=[]
  for f in files:
    d,T=get(f);A,B,C=zip(*T,strict=True);ad,s,O=arith(A,B,C);assert not any(s);D=[]
    for i,(V,n) in enumerate(zip(O,[d[0]*d[1],d[1]*d[2],len(T)],strict=True)):
       X=run(V,n,cap);D.append(X);print(f,i,X['initial'],X['additions'],X['chosen_trial'],flush=True)
    a,b,c=d;nn=0
    for i,j in product(range(a*b),range(b*c)):
       P=apply(D[0],[int(k==i)for k in range(a*b)]);Q=apply(D[1],[int(k==j)for k in range(b*c)])
       U=apply(D[2],[x*y for x,y in zip(P,Q,strict=True)])
       V=[0]*(a*c);g,r=divmod(i,b);s,h=divmod(j,c)
       if r==s:V[h*a+g]=1
       assert U==V;nn+=len(U)
    out.append(dict(source=f,products=len(T),format=d,full_exact_replay=nn,verified_additions=sum(q['additions']for q in D),scales=0,steps=D))
    (p/'F220-MATCHED-SIGNED-RESIDUAL-FOREST-CIRCUITS.json').write_text(json.dumps(out,indent=2)+chr(10));print('verified total',out[-1]['verified_additions'],flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2:])
