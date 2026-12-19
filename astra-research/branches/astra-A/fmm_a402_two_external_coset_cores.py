"""Join two independent exterior cosets, retaining the non-absorbable cores of both."""
from pathlib import Path
from itertools import combinations,product
from collections import defaultdict,Counter
import argparse,json,math,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('known',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);p.add_argument('--case-seconds',type=float,default=1.8);a=p.parse_args();start=time.monotonic();Z0=json.loads(a.source.read_bytes());known=json.loads(a.known.read_bytes());profile=json.loads(Path(Z0['source']).read_bytes());Z=json.loads(Path(profile['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v
 source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)));
 def dense(pair):return sum(pair[1]<<(i*dim[v])for i in pos(pair[0]))
 original={(t[u],t[v]):t[w]for t in seed};K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 for f in (f'FMM-A386-dyad-two-component-closure-{Z["pair"]}-main.json',f'FMM-A388-dyad-full-span-{Z["pair"]}.json'):
  W=json.loads(Path(f).read_bytes());K.update(map(tuple,W['extra_dyads']))
 P0=sorted(K,reverse=True);Y0=[dense(k)for k in P0];B0={};D=list(range(len(P0)))
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,x in enumerate(Y0):
  h=add(B0,x,1<<j)
  if h is not None:
   t=list(pos(h));r=root(t[0]);
   for q in t[1:]:D[root(q)]=r
 assert len(B0)==Z['rank'];components=defaultdict(list)
 for j in range(len(P0)):components[root(j)].append(j)
 def representation(x):
  h=0
  while x:
   k=(x&-x).bit_length()-1
   if k not in B0:return None
   y,j=B0[k];x^=y;h^=j
  return h
 def flag(V):
  F={0}
  for x in V:
   if x not in F:F|={x^y for y in F}
  return tuple(sorted(F))
 def compatible(p,q):return p[0]==q[0]or p[1]==q[1]
 def coset(q):
  U=list(map(tuple,q['extra_dyads']));A=[dense(p)for p in U];idx={p:i for i,p in enumerate(U)};E=[{j for j,t in enumerate(U)if not compatible(t,p)}for p in U];dom=any(not Q for Q in E);B=[];M=set();
  for y in A[1:]:
   h=representation(y^A[0]);assert h is not None;M.update(root(j)for j in pos(h))
  if not dom:
   C=set()
   for i,(p,r) in enumerate(U):
    for j in sorted(k for k in E[i] if k>i):
     q,s=U[j];anc=[idx[z]for z in ((p,s),(q,r))if z in idx]
     if not anc:C.add((i,j));continue
     if len(anc)==1:C.update(tuple(sorted({i,j,k}))for k in E[anc[0]]);continue
     C.update(tuple(sorted({i,j,k}))for k in E[anc[0]]&E[anc[1]])
     C.update(tuple(sorted({i,j,k,l}))for k in E[anc[0]]-E[anc[1]]for l in E[anc[1]]-E[anc[0]])
   done=set()
   for d in sorted(C,key=lambda x:(len(x),x)):
    if any(v0 in done for k in range(2,len(d))for v0 in combinations(d,k)):continue
    done.add(d)
    if any(j not in E[i]for i,j in combinations(d,2)):continue
    C0={};
    for i in d:add(C0,A[i],0)
    if len(C0)==len(d):B.append(d)
  return dom,M,U,A,B
 excluded={r['candidate']for r in known['runs'] if r['status'] in {'dominance','complete','quotient-flattening','other-mode-flattening'}};C=[(r['candidate'],coset(r))for r in Z0['runs'] if r['status']=='complete'];R=[];stats=Counter();witness=None
 for (i,L),(j,M) in combinations(C,2):
  dl,l,pl,a0,c0=L;dm,m,pm,b0,c1=M;total=dict(cosets=[i,j],overlap=len(l&m));t0=time.monotonic();F=0
  if i not in excluded or j not in excluded:status='single-unresolved'
  elif dl or dm:status='dominance'
  elif not l&m:status='component-disjoint'
  elif time.monotonic()-start>a.seconds:status='incomplete-limit'
  else:
   assert not representation(a0[0]^b0[0]) and representation(a0[0]^b0[0]) is None
   I=sorted({j for c in l|m for j in components[c]});P=[P0[k]for k in I]+pl+pm;Y=[Y0[k]for k in I]+a0+b0;T=[0]*dim[w];t=sum(P0[k] in original for k in I)
   for k in I:
    for j0 in pos(original.get(P0[k],0)):T[j0]^=Y0[k]
   H={}
   for x in T:add(H,x,0)
   r=len(H);q=t-1-r;status='complete';total.update(slots=t,target_rank=r,quotient_dim=q)
   if q<2:status='quotient-flattening'
   else:
    piv=sorted(H);labels=[]
    for x in Y:
     for k in piv:
      if x>>k&1:x^=H[k][0]
     labels.append(x)
    G=defaultdict(list)
    for k,x in enumerate(labels):G[x].append(k)
    occ=sorted(set(G)-{0});P1=len(I);P2=len(I)+len(a0);cores=set();visited=set()
    for X,Z1 in product(c0,c1):
     v0=[labels[P1+k]for k in X]+[labels[P2+k]for k in Z1];f=flag(v0)
     if len(f)<=1<<q:cores.add(f)
    total['core_flags']=len(cores)
    if not cores:status='two-core-dimension'
    for f in sorted(cores):
     uz=set(f);pivots=[x for x in occ if x not in uz];d=q-(len(f).bit_length()-1)
     for U in combinations(pivots,d):
      F+=1
      if F%64==0 and (time.monotonic()-t0>a.case_seconds or time.monotonic()-start>a.seconds):status='incomplete-limit';break
      h=flag(f+U)
      if len(h)!=1<<q or h in visited:continue
      visited.add(h);J0=[j0 for x in h for j0 in G.get(x,[])];
      if len(J0)<r+q:continue
      B={};Crown=[]
      for j0 in J0:
       if add(B,Y[j0],0) is None:Crown.append(j0)
      if len(B)==r+q:
       # The complete witness is recovered after the pilot, when this explicit span is found.
       status='candidate-short-cover';witness=dict(cosets=[i,j],basis_pairs=[P[j0]for j0 in Crown],basis_indices=Crown,slot_count=t,rank=r+q,target_slices=list(map(hex,T)),component_ids=sorted(l|m));break
     if status not in {'complete','two-core-dimension'}:break
    total['visited_flags']=len(visited)
  total.update(status=status,extension_bases=F);R.append(total);stats[status]+=1
  if witness:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),known=str(a.known),pair=Z['pair'],summary=stats,cases=R,witness=witness,elapsed=time.monotonic()-start,scope='Two specified distinct nonzero F2 cosets are independent. If their union permits a strict improvement, each class has zero total assigned opposite-mode word and neither can be absorbed, since each single class is already excluded. Hence both require non-absorbable cores. Only the two named cosets are allowed; q1+q2 is NOT included.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],stats=stats,witness=witness,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
