"""Independently verify and diversify the rank33 binary oblique restriction bank."""
from pathlib import Path
import collections,itertools,json,time
from functools import lru_cache
from binary425_D109_single_axis_tangent import bits,triple,target
from binary425_D114_pair_span_exact_hyperplanes import quick_rank
trip=lru_cache(maxsize=240000)(triple)
def calc(T):
 v=0
 for t in T:v^=trip(t)
 return v
SRC=json.loads(Path('binary425-D140-nearby-catalog-verified.json').read_bytes())['sources']
def trans(x,m,n):return sum(((x>>(i*n+j))&1)<<(j*m+i)for i in range(m)for j in range(n))
def convert(T):return [(trans(a,2,4),trans(c,5,2),trans(b,4,5))for a,b,c in T]
def cls(z,m,n):return quick_rank(m,[(z>>(i*n))&((1<<n)-1)for i in range(m)])
def profiles(T):
 C=collections.Counter(tuple(cls(x,m,n)for x,(m,n)in zip(t,((4,2),(2,5),(5,4))))for t in T)
 return tuple(sorted(C.items()))
def nearflags(path):
 L=path.read_text().splitlines();i=0
 while i<len(L):
  s=L[i].split();i+=1
  if not s or s[0]not in ('NEUTRAL','SUCCESS'):continue
  t,u,v,e,r=map(int,s[1:]);T=[]
  while i<len(L)and len(T)<r:
   vals=L[i].split();i+=1
   if len(vals)!=3:break
   T.append(tuple(map(int,vals)))
  if len(T)!=r:continue
  U=convert(T);assert calc(U)==target and all(all(x)for x in U),(t,u,v,e,r)
  yield {'source_id':t,'source':SRC[t]['source'],'chart':[u,v],'literal_rank':e,'rank':r,'terms':U}
def main():
 P=Path('binary425-D141-oblique-restriction.log')
 G={}
 for r in nearflags(P):G.setdefault(tuple(sorted(r['terms'])),r)
 assert len(G)>0
 T=list(G.values())
 print('independently verified',len(T),'source hist',collections.Counter(z['source_id']for z in T),flush=True)
 if any(z['rank']<=32 for z in T):
  A=next(x for x in T if x['rank']<=32)
  Path('binary425-D142-RANK32-EXACT.json').write_text(json.dumps(A,indent=2)+'\n')
  print('EXACT RANK',A['rank']);return
 D0={};out=[]
 for r in sorted(T,key=lambda r:(r['source_id']<=3,r['source_id'],r['literal_rank'])):
  K=(r['source_id'],tuple(r['chart']),profiles(r['terms']))
  if K in D0:continue
  D0[K]=1;out.append(r)
 print('diverse chart+rank profile states',len(out),collections.Counter(z['source_id']for z in out),flush=True)
 Path('binary425-D142-exact-oblique-rank33-pool.json').write_text(json.dumps({'shape':[4,2,5],'pool':out},separators=(',',':'))+'\n')
 with open('binary425-D142-exact-oblique-rank33-pool.txt','w')as f:
  print(len(out),file=f)
  for r in out:
   print('4 2 5 33',file=f)
   for a in range(3):
    for v in r['terms']:
     print(*[(v[a]>>i)&1 for i in range([8,10,20][a])],file=f)
if __name__=='__main__':main()
