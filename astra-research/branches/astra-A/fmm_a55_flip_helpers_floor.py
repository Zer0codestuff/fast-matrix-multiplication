"""Refine principal-part connectivity by counting necessary initially integral helpers."""
from fmm_a52_flip_span_closure import DSU,bases
from fmm_a53_principal_partition_floor import *
from itertools import combinations

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('part',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--helpers',type=int,default=1);p.add_argument('--pair-masks',default='1,2,3,4,5,6,7');a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  D=json.loads(a.part.read_bytes());atoms=[set(v['ids']) for v in D['optimal_relaxed_partition']]
  dirty=set().union(*atoms);assert len(atoms)==3 and len(dirty)==36
  I=set(range(len(T)))-dirty
  V=[[tuple(map(F,primitive(t[k])[0])) for t in T] for k in range(3)]
  Vm=[[tuple(map(calc_mod,t)) for t in v] for v in V]
  Mask=[[sm(t) for t in v] for v in V]
  cache={}
  def bs(k,r):
     q=(k,tuple(r))
     if q not in cache:cache[q]=bases([V[k][i] for i in r])
     return cache[q]
  def share(A,B):
     a,am,ma,ok=A;b,bm,mb,ck=B
     if len(a)==len(b)==1:return False
     if not ma&mb:return False
     if len(a)==1 and ma&mb!=ma:return False
     if len(b)==1 and ma&mb!=mb:return False
     if ok and ck and not model(am+[tuple((-x)%P for x in t) for t in bm],True,False):return False
     return bool(model(a+[sc(v,-1) for v in b]))
  def close(rr):
     rr=tuple(sorted(rr));Q=DSU(len(rr))
     for k in range(3):
       D0={}
       for j,i in enumerate(rr):
          b=V[k][i]
          if b in D0:Q.union(j,D0[b])
          else:D0[b]=j
     while True:
       G=[[rr[j] for j in w] for w in Q.groups()]
       if len(G)==1:return G
       allbs=[[(k,bs(k,w)) for w in G] for k in range(3)]
       edges=[]
       for A in allbs:
          for i,j in combinations(range(len(A)),2):
             if share(A[i][1],A[j][1]):edges.append((i,j))
       if not edges:return G
       lookup={i:j for j,i in enumerate(rr)}
       for i,j in edges:Q.union(lookup[G[i][0]],lookup[G[j][0]])
       assert time.monotonic()-start<a.seconds
  def inside(k,h,A):
     B,Bm,mask,good=A
     if len(B)==1:return B[0]==V[k][h]
     if Mask[k][h]&mask!=Mask[k][h]:return False
     if good and not model(Bm+[tuple((-x)%P for x in Vm[k][h])],True,False):return False
     return bool(model(B+[sc(V[k][h],-1)]))
  R=[];E={}
  shared_clean=set()
  for k in range(3):
     gg=defaultdict(list)
     for x in sorted(I):gg[V[k][x]].append(x)
     for r in gg.values():shared_clean.update(combinations(r,2))
  for n in range(1,8):
     J=set().union(*(atoms[i] for i in range(3) if (n>>i)&1))
     G=close(J);H=[];pair=None;tested_pairs=0
     if len(G)==1:cost=0;good=None
     else:
       allbs=[[(k,bs(k,r)) for r in G] for k in range(3)]
       for i in sorted(I):
         if any(inside(k,i,b) for A in allbs for k,b in A):H.append(i)
       good=next((x for x in H if len(close(J|{x}))==1),None)
       cost=1 if good is not None else 2
       if cost==2 and a.helpers>=2 and n in set(map(int,a.pair_masks.split(','))):
          pair_pool=shared_clean|{tuple(sorted((x,y))) for x in H for y in I if x!=y}
          for x,y in sorted(pair_pool):
             tested_pairs+=1
             if len(close(J|{x,y}))==1:pair=(x,y);break
             assert time.monotonic()-start<a.seconds
          if pair is None:cost=3
     E[n]=len(J)-1+cost
     row=dict(atom_mask=n,dirty=len(J),closure=G,helpers_that_can_start=H,single_connecting_helper=good,pair_connecting_helper=pair,tested_helper_pairs=tested_pairs,helper_floor=cost,
              flip_cost_floor=E[n])
     R.append(row);print(n,len(J),list(map(len,G)),len(H),good,cost,tested_pairs,pair,flush=True)
     assert time.monotonic()-start<a.seconds
  packs=[(1,2,4),(1,6),(2,5),(3,4),(7,)]
  L=min((sum(E[u] for u in g),g) for g in packs)
  ans=dict(format=sh,rank=len(T),prime=P,results=R,relaxed_best_partition=L[1],lower_bound=L[0],
       scope='At most requested number of initially integral helpers tested exhaustively per principal zero-sum union; larger count is a proved lower bound under full span-contact closure.')
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(ans['relaxed_best_partition'],ans['lower_bound'],flush=True)
if __name__=='__main__':main()
