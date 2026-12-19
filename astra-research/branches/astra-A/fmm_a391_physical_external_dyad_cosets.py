"""Finite census of external dyad cosets from exact matrix-multiplication automorphisms."""
from pathlib import Path
from itertools import permutations
from collections import Counter,defaultdict
import argparse,json,time,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a377_physical_gauge_binary_trade_circuits import transform

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('seeds',type=Path,nargs='+');p.add_argument('--depth2',type=int,default=100);p.add_argument('--top',type=int,default=40);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v;main=json.loads(Path(Z['source']).read_bytes());n=main['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(Path(Z['source']))));assert len(seed)==main['m']
 orig={(t[u],t[v]):t[w]for t in seed};K=set(orig)
 for f in Z['sources']:
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 # Whole saturated span dictionary, used to identify which proven components would merge.
 for f in (f'FMM-A386-dyad-two-component-closure-{Z["pair"]}-main.json',f'FMM-A388-dyad-full-span-{Z["pair"]}.json'):
  K.update(map(tuple,json.loads(Path(f).read_bytes())['extra_dyads']))
 def dense(h):return sum(h[1]<<(i*dim[v])for i in pos(h[0]))
 P=sorted(K);D=list(range(len(P)));B={};H={}
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,k in enumerate(P):
  x=dense(k);h=1<<j
  while x:
   i=x.bit_length()-1
   if i not in B:B[i]=(x,h);break
   y,b=B[i];x^=y;h^=b
  if not x:
   ids=list(pos(h));r=root(ids[0]);
   for j0 in ids[1:]:D[root(j0)]=r
 for j,p0 in enumerate(P):
  if p0 in orig:H.setdefault(root(j),[]).append(orig[p0])
 def reduce(x):
  q=h=0
  while x:
   i=x.bit_length()-1
   if i in B:
    y,c=B[i];x^=y;h^=c
   else:z=1<<i;q^=z;x^=z
  return q,h
 S=[next(iter(read(f)))for f in a.seeds];assert all(len(Q)==len(seed)for Q in S)
 M=[(k,i,j)for k,d in enumerate(n)for i,j in permutations(range(d),2)];rng=random.Random(938123);cases=[(i,(q,))for i in range(len(S)) for q in M];cases.extend((rng.randrange(len(S)),tuple(rng.sample(M,2)))for r in range(a.depth2));snapshot={};G=defaultdict(list);counts=Counter()
 for it,(i,Q) in enumerate(cases):
  T=S[i]
  for q in Q:T=transform(T,n,q)
  for slot,t in enumerate(T):
   p0=(t[u],t[v]);
   if p0 in snapshot or p0 in K:continue
   q0,hh=reduce(dense(p0));assert q0
   snapshot[p0]=(q0,hh,it,slot);G[q0].append(p0)
  if it%200==0:print(dict(pair=Z['pair'],processed=it,distinct_outside=len(snapshot),cosets=len(G),elapsed=time.monotonic()-start),flush=True)
 R=[]
 for q,Y in G.items():
  counts[len(Y)]+=1
  if len(Y)<2:continue
  h0=snapshot[Y[0]][1];W=set()
  for p0 in Y[1:]:W.update(root(i)for i in pos(h0^snapshot[p0][1]));
  H0={};ww=[g for k in W for g in H.get(k,[])];
  for x in ww:add(H0,x,0)
  R.append(dict(residue=hex(q),observed=len(Y),baseline=len(ww),output_rank=len(H0),merged_components=len(W),example_xy=list(Y[0]),dyads=[dict(pair=y,seed=cases[snapshot[y][2]][0],gauge=cases[snapshot[y][2]][1],slot=snapshot[y][3])for y in Y]))
 X=sorted(R,key=lambda q:(-(q['baseline']>q['output_rank']),-q['observed'],-(q['baseline']-q['output_rank']),q['baseline'],q['residue']))[:a.top]
 best=sorted(R,key=lambda q:(-(q['baseline']>q['output_rank']),-(q['baseline']-q['output_rank']),-q['observed'],q['baseline'],q['residue']))[:a.top//2];ids={q['residue']for q in X};X.extend(q for q in best if q['residue']not in ids)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],seeds=list(map(str,a.seeds)),gauge_cases=len(cases),depth2=a.depth2,baseline=len(K),span_rank=len(B),external_dyads=len(snapshot),external_cosets=len(G),occupancy=sorted(counts.items()),candidates=X,elapsed=time.monotonic()-start,scope='Finite exact 1-transvection census at listed seeds plus sampled 2-transvection compositions. External cosets reduced into common base-span quotient; all listed candidates have at least two observed rank-one dyads. Observed member lists are not saturated.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],cases=len(cases),outside=len(snapshot),cosets=len(G),occupancy=sorted(counts.items()),sample=[(q['observed'],q['baseline'],q['output_rank'])for q in X[:5]],elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
