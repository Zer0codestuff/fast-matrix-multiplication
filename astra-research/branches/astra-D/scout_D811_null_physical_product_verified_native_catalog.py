#!/usr/bin/env python3
"""Independent exact native-axis parser; only exact nonzero verified tapes are priced."""
from pathlib import Path
from itertools import product, permutations
from math import lcm
import collections,json,sys,numpy as np,re
from fractions import Fraction as Q

def ij(p):
 if ',' in p:
  a,b=p.split(',');return (int(a)-1,int(b)-1)
 assert len(p)==2,p
 return (int(p[0])-1,int(p[1])-1)
def ls(s,letter):
 s=s.replace(' ','')
 if not s.startswith(('+','-')):s='+'+s
 rr={}
 for e in re.findall(r'[+-][^+-]+',s):
  m=re.fullmatch(r'([+-])(?:(\d+(?:/\d+)?)\*?)?'+letter+r'([0-9,]+)',e)
  assert m,(s,e)
  x=Q(m[2]or'1')*(-1 if m[1]=='-'else 1)
  a=int(m[3])-1 if letter=='m' else ij(m[3])
  rr[a]=rr.get(a,0)+x
 return {a:x for a,x in rr.items() if x}
def load(R):
 t={}
 for m in R['multiplications']:
  s=re.fullmatch(r'm(\d+)\s*=\s*\(([^()]*)\)\s*\*\s*\(([^()]*)\)\s*',m)
  assert s,(R.get('file'),m)
  x,y=ls(s[2],'a'),ls(s[3],'b')
  k=int(s[1])-1
  assert k not in t
  t[k]=(x,y,{})
 assert list(sorted(t))==list(range(R['rank']))
 outs=set()
 for c in R['elements']:
  m=re.fullmatch(r'c([0-9,]+)\s*=\s*(.*)',c)
  assert m
  ii,jj=ij(m[1])
  assert (ii,jj) not in outs
  outs.add((ii,jj))
  for k,q in ls(m[2],'m').items():t[k][2][jj,ii]=q
 assert all(all(x for x in t[k]) for k in t)
 a=1+max(u for u,v in outs);c=1+max(v for u,v in outs)
 b=1+max([v for x,_,_ in t.values() for _,v in x]+[u for _,y,_ in t.values() for u,_ in y])
 assert sorted([a,b,c])==sorted(R['format'])
 C={}
 for row in t.values():
  for (p,x),(q,y),(r,z) in product(*[ea.items() for ea in row]):
   C[p,q,r]=C.get((p,q,r),0)+x*y*z
 G={((i,j),(j,k),(k,i)):1 for i,j,k in product(range(a),range(b),range(c))}
 bad={k:(C.get(k,0),G.get(k,0)) for k in set(C)|set(G) if C.get(k,0)!=G.get(k,0)}
 assert not bad,(R.get('file'),len(bad))
 return (a,b,c),[t[k] for k in range(len(t))]

def masks(D,T):
    As=[]
    for j in range(3):
      J=[]
      for row in T:
        s=row[j];den=lcm(*(x.denominator for x in s.values()))
        assert max(abs(int(x*den)) for x in s.values())<10**7
        G=np.zeros((D[j],D[(j+1)%3]),dtype='int64')
        for (u,v),x in s.items():G[u,v]=int(x*den)
        J.append(G)
      As.append(np.array(J))
    z=[]
    for j in range(3):
        a,b=As[j],As[(j+1)%3]
        r=np.nonzero(np.all((a@b)==0,axis=(1,2)))[0]
        if len(r)==0:z.append((0,0,[]));continue
        adj=np.all((a[r,None]@b[None,r])==0,axis=(2,3))
        adj=adj&adj.T
        S=sorted(map(int,r[clique(adj)]))
        z.append((len(r),len(S),S))
    return z

def clique(adj):
 best=[]
 def fn(lst,P):
  nonlocal best
  if len(P)+len(lst)<=len(best):return
  if len(lst)>len(best):best=lst.copy()
  while len(P)+len(lst)>len(best):
   i=P.pop();fn(lst+[i],[j for j in P if adj[i,j]])
 fn([],list(range(len(adj))))
 return best

def run(cap):
 DB=json.load(open('../../../.local/ref/renew/solven.json'))['schemes']
 E=[(i,x) for i,x in enumerate(DB) if 'Q' in x['fields'] and max(x['format'])<=cap and x.get('multiplications') and x.get('elements')]
 print(len(E),'seed candidates',flush=True)
 pos=[];fail=[];n=0
 for i,x in E:
  try:
   D,T=load(x); n+=1
   z=masks(D,T)
   m=max(q[1] for q in z)
   if m:
    f=(i,D,x['rank'],z,x.get('file'),m)
    pos.append(f)
    print(f,flush=True)
  except Exception as e:fail.append([i,(str(e) or repr(e))[:220]])
 o={'catalog_candidates':len(E),'max_axes':cap,'exact_native_base_tapes':n,'failure_counts':fail,'positive':sorted(pos,key=lambda q:(q[-1]/q[2],q[-1]),reverse=True)}
 Path(f'scout-D811-null-physical-product-verified-native-catalog-cap{cap}.json').write_text(json.dumps(o,indent=2)+'\n')
 print('exact verified:',n,'positive:',len(pos),'failures',len(fail),flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 8)
