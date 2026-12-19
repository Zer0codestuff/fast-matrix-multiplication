"""Find new shared addition nodes by exact associative regrouping of live triples."""
from pathlib import Path
from collections import defaultdict
from argparse import ArgumentParser
from itertools import combinations
import json
from audit_D36_ternary313_linear_DAG import expand
from verify_tensor import read,check

def encode(G,n):
 V=[0]+[1<<(20*i)for i in range(n)]
 def ref(j):return V[abs(j)]*(-1 if j<0 else 1)
 for a,b in G:V.append(ref(a)+ref(b))
 return V

def assemble(G,outputs,n,patch=None):
 M={i:i for i in range(n+1)};Z=[]
 def gate(i):
    if patch is not None:
       pattern,alter=patch
       # Bridge receives the virtual final id.
       if i==n+len(G)+1:return pattern
       if i in alter:return alter[i]
    return G[i-n-1]
 def emit(j):
    k=abs(j)
    if k not in M:
       ops=gate(k);D=[r for p in ops if (r:=emit(p))]
       if not D or len(D)==2 and D[0]==-D[1]:M[k]=0
       elif len(D)==1:M[k]=D[0]
       else:Z.append(tuple(D));M[k]=n+len(Z)
    return M[k]*(-1 if j<0 else 1)
 out=[emit(j)for j in outputs]
 return Z,out

def one(S,R,maxround):
 n=S['source_inputs'];G=list(map(tuple,S['gates_signed_binary_adds']));out=list(S['outputs_signed_refs']);log=[]
 for q in range(maxround):
  V=encode(G,n);old=set(V)|{-v for v in V};J=defaultdict(list);B=defaultdict(list)
  for i,v in enumerate(V[1:],1):B[v].append(i);B[-v].append(-i)
  def ref(i):return V[abs(i)]*(-1 if i<0 else 1)
  for m,(a,b)in enumerate(G,n+1):
     seeds=[tuple(sorted((a,b)))];C=set(seeds)
     for U in seeds:
        if len(U)==5:continue
        for j,q0 in enumerate(U):
           if abs(q0)<=n:continue
           p,r=G[abs(q0)-n-1]
           if q0<0:p=-p;r=-r
           W=tuple(sorted(U[:j]+U[j+1:]+(p,r)))
           if W not in C:C.add(W);seeds.append(W)
     for U in seeds:
        if len(U)<3:continue
        for i,j in combinations(range(len(U)),2):
           a0,b0=U[i],U[j];z=ref(a0)+ref(b0)
           if not z or z in old:continue
           x=V[m]-z
           rs=next((k for k in B.get(x,())if abs(k)<m),None)
           if x==0:rs=0
           if rs is None:continue
           s=1 if z>0 else -1
           J[s*z].append((m,s*a0,s*b0,s,rs))
  best=len(G);bestst=None
  for key,Q in J.items():
    by=defaultdict(list)
    for x in Q:by[x[0]].append(x)
    K=sorted(by)
    if len(K)<2:continue
    for earliest in K[:min(3,len(K)-1)]:
       options=[k for k in K if k>=earliest]
       subsets=[options]
       if len(options)<6:
          subsets+=([earliest]+list(x)for z in range(1,len(options)-1)for x in combinations(options[1:],z))
       for _,x,y,s,v in by[earliest]:
          for U in subsets:
             k0=n+len(G)+1;change={}
             for k in U:
               _,_,_,sign,other=by[k][0]
               change[k]=(sign*k0,other)
             G0,out0=assemble(G,out,n,((x,y),change))
             if len(G0)<best:
                best=len(G0);bestst=G0,out0,(x,y),U
  if bestst is None:break
  G0,out0,xy,U=bestst
  log.append(dict(added_bridge=xy,rewired=U,before=len(G),after=len(G0)))
  G,out=G0,out0
 T=dict(stage=S['stage'],method='exact 3/4/5-term associative bridge synthesis',source_inputs=n,additions=len(G),gates_signed_binary_adds=G,outputs_signed_refs=out,bridge_steps=log)
 assert expand(T)==R
 return T

def run(opt):
 P=Path(opt.input);D=json.loads(P.read_text());Z=[]
 for i,z in enumerate(D['schemes']):
    if opt.select is not None and i not in opt.select:continue
    p=Path(z['source'])
    if not p.exists():p=P.parent/p
    A=json.loads(p.read_text());S=[one(S,R,opt.rounds)for S,R in zip(z['stages'],(A['u'],A['v'],[list(t)for t in zip(*A['w'],strict=True)]),strict=True)]
    shape,T,_,_,sha=read(p);v=check(shape,T,'ZT');assert v['active_products']==313 and v['violations']==0
    q=dict(source=str(p),source_sha256=sha,multiplications=313,stages=S,naive_direct_additions=v['naive_additions_total'],linear_additions=sum(s['additions']for s in S))
    print(i,p.name,[s['additions']for s in z['stages']],[s['additions']for s in S],q['linear_additions'],flush=True);Z.append(q)
 Path(opt.output).write_text(json.dumps(dict(model=D['model'],source_dag=P.name,schemes=Z),indent=2)+'\n')

if __name__=='__main__':
 P=ArgumentParser();P.add_argument('input');P.add_argument('output');P.add_argument('--rounds',type=int,default=30);P.add_argument('--select',type=int,nargs='+');run(P.parse_args())
