"""Exact gate-to-earlier-equivalent rewiring with live-use local optimization."""
from pathlib import Path
from collections import defaultdict
from argparse import ArgumentParser
import random,json
from audit_D36_ternary313_linear_DAG import expand
from verify_tensor import read,check

def one(S,R,seeds,passes):
 n=S['source_inputs'];Old=list(map(tuple,S['gates_signed_binary_adds']));V=[0]+[1<<(20*i)for i in range(n)]
 def ref(x):return V[abs(x)]if x>=0 else -V[-x]
 for a,b in Old:V.append(ref(a)+ref(b))
 H=defaultdict(list);P=[[]]+[[]for i in range(n)]
 for i in range(1,len(V)):
    z=V[i]
    if z:H[z].append(i);H[-z].append(-i)
 for i in range(n+1,len(V)):
    z=V[i];Q=set([tuple(sorted(Old[i-n-1]))])
    if not z:Q.add(())
    else:
       Q.update((u,)for u in H[z]if abs(u)!=i)
       for j in range(1,len(V)):
         if j==i:continue
         for a in (j,-j):
            if V[j]==0:continue
            for b in H[z-ref(a)]:
               if abs(b)<abs(a)or not V[abs(b)]or abs(b)==i:continue
               Q.add(tuple(sorted((a,b))))
    P.append(tuple(sorted(Q)))
 origin=[() for _ in range(n+1)]+[tuple(sorted(q))for q in Old]
 best=len(Old);bestT=origin.copy()
 for seed in range(seeds):
   rand=random.Random(seed*7693+3832);T=bestT.copy() if seed%3 else origin.copy();N=[0]*len(V);cost=0
   def plus(x):
      nonlocal cost
      j=abs(x)
      if j<=n:return
      N[j]+=1
      if N[j]==1:
         cost+=len(T[j])==2
         for u in T[j]:plus(u)
   def minus(x):
      nonlocal cost
      j=abs(x)
      if j<=n:return
      assert N[j]>0;N[j]-=1
      if not N[j]:
         cost-=len(T[j])==2
         for u in T[j]:minus(u)
   for out in S['outputs_signed_refs']:plus(out)
   order=list(range(n+1,len(V)))
   for t in range(passes):
     rand.shuffle(order);changes=0
     for i in order:
       if not N[i]or len(P[i])<=1:continue
       old=T[i]
       for u in old:minus(u)
       cost-=len(old)==2
       L=[];best0=10**9
       blocked={}
       def reaches(j):
          j=abs(j)
          if j==i:return True
          if j<=n:return False
          z=blocked.get(j)
          if z is None:z=any(reaches(q)for q in T[j]);blocked[j]=z
          return z
       for Q in P[i]:
          if Q!=old and any(reaches(u)for u in Q):continue
          for u in Q:plus(u)
          k=cost+(len(Q)==2)
          if k<best0:best0=k;L=[Q]
          elif k==best0:L.append(Q)
          for u in Q:minus(u)
       new=rand.choice(L);T[i]=new
       cost+=len(new)==2
       for u in new:plus(u)
       if new!=old:changes+=1
     if cost<best:best=cost;bestT=T.copy()
     if not changes:break
 M={i:i for i in range(n+1)};Z=[]
 def emit(i):
    j=abs(i)
    if j not in M:
       Y=[emit(q)for q in bestT[j]];Z0=[q for q in Y if q]
       if len(Z0)==0 or len(Z0)==2 and Z0[0]==-Z0[1]:M[j]=0
       elif len(Z0)==1:M[j]=Z0[0]
       else:Z.append(Z0);M[j]=n+len(Z)
    return M[j]*(-1 if i<0 else 1)
 outputs=[emit(i)for i in S['outputs_signed_refs']]
 J=dict(stage=S['stage'],method='exact dynamic acyclic internal gate rewiring',additions=len(Z),source_inputs=n,gates_signed_binary_adds=Z,outputs_signed_refs=outputs)
 assert expand(J)==R and len(Z)<=best
 return J

def run(opt):
 P=Path(opt.input);D=json.loads(P.read_text());Z=[]
 for i,z in enumerate(D['schemes']):
    if opt.select is not None and i not in opt.select:continue
    p=Path(z['source'])
    if not p.exists():p=P.parent/p
    A=json.loads(p.read_text());S=[one(S,R,opt.seeds,opt.passes)for S,R in zip(z['stages'],(A['u'],A['v'],[list(t)for t in zip(*A['w'],strict=True)]),strict=True)]
    shape,T,_,_,sha=read(p);v=check(shape,T,'ZT');assert v['active_products']==313 and v['violations']==0
    q=dict(source=str(p),source_sha256=sha,multiplications=313,stages=S,naive_direct_additions=v['naive_additions_total'],linear_additions=sum(s['additions']for s in S))
    print(i,p.name,[s['additions']for s in z['stages']],[s['additions']for s in S],q['linear_additions'],flush=True);Z.append(q)
 Path(opt.output).write_text(json.dumps(dict(model=D['model'],source_dag=P.name,schemes=Z),indent=2)+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('input');P.add_argument('output');P.add_argument('--seeds',type=int,default=80);P.add_argument('--passes',type=int,default=12);P.add_argument('--select',type=int,nargs='+');run(P.parse_args())
