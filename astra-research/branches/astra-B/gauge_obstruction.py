"""Find verifiable disjoint unequal dyadic potential cycles in the public DAGs."""
import sys,random,json,collections
from pathlib import Path
from slp_tools import parse,prune,transpose
from gauge_public import collapse
r=random.Random(310)

def find(n,N):
 raw=[];names={}
 def e(u,v,k,src):raw.append((u,v,k,src))
 z=len(N)
 for i in range(n):e(z,i,0,-1)
 for j,(_,a,b) in enumerate(N[n:],n):
  for i,s,k in (a,b):e(i,j,-k,i)
 paths=[[] for i in range(z+1)]
 for id,(u,v,k,s) in enumerate(raw):paths[u].append((v,k,id));paths[v].append((u,-k,id))
 outcomes={}
 def check(A):
  assert all(raw[u][1]==raw[v][0] for u,v in [])
  assert all((raw[x][1] if sg==1 else raw[x][0])==(raw[y][0] if tg==1 else raw[y][1]) for (x,sg),(y,tg) in zip(A,A[1:]+A[:1]))
  assert sum(raw[x][2]*sg for x,sg in A)!=0
  return frozenset(raw[x][-1] for x,sg in A if raw[x][-1]>=0)
 for rnd in range(650):
  for pp in paths:r.shuffle(pp)
  seeds=list(range(z+1));r.shuffle(seeds)
  V={};P={}
  for seed in seeds:
   if seed in V:continue
   V[seed]=0;P[seed]=[]
   todo=collections.deque([seed])
   while todo:
    x=todo.popleft()
    for y,k,id in paths[x]:
     u,v,ks,src=raw[id];s=1 if (x,y)==(u,v) else -1
     if y not in V:
      todo.append(y);V[y]=V[x]+k;P[y]=P[x]+[(id,s)]
     elif V[y]!=V[x]+k:
      l=0
      for s1,t1 in zip(P[x],P[y]):
       if s1!=t1:break
       l+=1
      A=P[x][l:]+[(id,s)]+[(j,-sg) for j,sg in reversed(P[y][l:])];K=check(A)
      if K not in outcomes:outcomes[K]=A
 keys=sorted(outcomes,key=lambda c:(len(c),tuple(sorted(c))))
 keys=[x for i,x in enumerate(keys) if not any(y<x for y in keys[:i])]
 dis=[]
 def dfs(ks,seen,selection):
  nonlocal dis
  if len(dis)<len(selection):dis=selection
  for i,t in enumerate(ks):
   if not t&seen:dfs(ks[i+1:],seen|t,selection+[t])
 dfs(keys,frozenset(),[])
 cert=[dict(sources=sorted(K),cycle=[(raw[j],s) for j,s in outcomes[K]]) for K in dis]
 return dict(nodes=len(N),distinct_inconsistent_cycles=len(outcomes),minimal_cycles=len(keys),disjoint_certs=cert)
if __name__=='__main__':
 out={}
 for k in ['L','R','Pt']:
  x=parse(f'sources/201_{k}.slp',16,48) if k!='Pt' else parse('201-Pt.slp',16,48)
  n,N,O=collapse(prune(x));out[k]=find(n,N)
  print(k,len(out[k]['disjoint_certs']),out[k])
 Path('gauge-obstruction.json').write_text(json.dumps(out,indent=2)+'\n')
