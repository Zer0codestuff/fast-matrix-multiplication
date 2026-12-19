"""Explicit 0/±1 cover/pack at the volume limit when one leaf axis is 1."""
from collections import Counter,defaultdict
from itertools import product
import json,sys

def build(m,p,c,cover):
 assert m>=1 and 1<=c<=p;k,r=divmod(p,c);P=(m*r+(c-1 if cover else 0))//c
 count=m*r if cover else P*c
 if count==0:return dict(calls=m*k,core='direct',residual_edges=0,decode_cross_edges=0)
 # Each real incidence is one desired residual cell. Parallel edges represent distinct columns.
 G=[Counter()for i in range(m)];original=[Counter()for i in range(m)];col=[0]*m
 for j in range(count):
  u,v=j//r,j//c;G[u][v]+=1;original[u][v]+=1;col[v]+=1
 # Complete to a c-regular bipartite multigraph on m+m vertices.
 j=0
 for i in range(m):
  missing=c-sum(G[i].values());assert missing>=0
  while missing:
   while col[j]==c:j+=1
   push=min(missing,c-col[j]);G[i][j]+=push;missing-=push;col[j]+=push
 assert all(z==c for z in col)
 rowmiss=[set()for i in range(m)];jobcols=[{}for j in range(P)];jobrows=[set()for j in range(P)];rowslots=[set()for i in range(m)]
 for shade in range(c):
  match=[-1]*m
  def augment(u,seen):
   for v,n in G[u].items():
    if n and v not in seen:
     seen.add(v)
     if match[v]<0 or augment(match[v],seen):match[v]=u;return True
   return False
  for u in range(m):assert augment(u,set())
  for v,u in enumerate(match):
   G[u][v]-=1
   if original[u][v]:
    original[u][v]-=1;assert shade not in rowmiss[u] and shade not in jobcols[v];rowmiss[u].add(shade);jobcols[v][shade]=u;jobrows[v].add(u);rowslots[u].add(v)
 assert all(not any(g.values())for g in original)
 assert all(len(q)<=c for q in jobcols) and sum(map(len,jobcols))==count
 if cover:assert all(len(q)==r for q in rowmiss)
 else:assert all(len(q)==c for q in jobcols)
 # Baseline direct calls read any kc coordinates outside the full r-sized missing set.
 for u in range(m):
  if len(rowmiss[u])<r:rowmiss[u].update(sorted(set(range(p))-rowmiss[u])[:r-len(rowmiss[u])]);assert len(rowmiss[u])==r
  assert len(set(range(p))-rowmiss[u])==k*c
 # Independent proof of invertible residual panel: build the particular sparse dependencies
 # from the colored graph, test exact diagonal and topological elimination, no field operations.
 edges=0
 for x in range(c):
  Q={j:z[x]for j,z in enumerate(jobcols)if x in z};assert len(set(Q.values()))==len(Q)
  H={j:{i for i,v in Q.items()if i!=j and v in jobrows[j]}for j in Q};edges+=sum(map(len,H.values()));assert all(abs(i-j)==1 for i,N in H.items()for j in N)
  while H:
   T={j for j,h in H.items()if not h};assert T;H={j:h-T for j,h in H.items()if j not in T}
 # Each equation has a unit diagonal and an acyclic off-diagonal graph.
 calls=m*k+P;assert calls==(m*p+(c-1 if cover else 0))//c
 return dict(calls=calls,core='parity+direct',residual_edges=count,decode_cross_edges=edges)

def twocolor(L,p,c):
 assert p>=c and L*c>=2*p and L>=2
 sizes=((L+2)//3,(L+1)//3,L//3);assert sum(sizes)==L and max(sizes)*2<=L
 caps=[min(p,c*s)for s in sizes];d=[];left=2*p
 for cap in caps:
  d.append(min(cap,left));left-=d[-1]
 assert left==0 and sum(d)==2*p
 pair=[p-z for z in d];assert sum(pair)==p
 assert all(sum(pair)-pair[i]==d[i]<=sizes[i]*c for i in range(3))
 return sizes,pair
if __name__=='__main__':
 N=int(sys.argv[1]) if len(sys.argv)>1 else 18;tested=edges=off=0
 for m,p,c in product(range(1,N+1),repeat=3):
  if c>p:continue
  for cover in (False,True):
   r=build(m,p,c,cover);tested+=1;edges+=r['residual_edges'];off+=r['decode_cross_edges']
 for L,p,c in product(range(2,N+1),range(1,N+1),range(1,N+1)):
  if p>=c and L*c>=2*p:twocolor(L,p,c)
 large=[build(199,211,79,q)for q in(False,True)]
 print(json.dumps(dict(width_bound=N,tested=tested,residual_edges=edges,off_diagonal_edges=off,large_199_211_79=large),indent=2))
