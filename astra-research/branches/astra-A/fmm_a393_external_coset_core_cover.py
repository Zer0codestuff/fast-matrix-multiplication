"""Single affine-coset cover with forced non-absorbable Segre cores of size at most four."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import argparse,json,math,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=52);p.add_argument('--case-seconds',type=int,default=8);p.add_argument('--tests',type=int,default=1200000);p.add_argument('--export',action='store_true');p.add_argument('--only',type=int,nargs='*');a=p.parse_args();start=time.monotonic();Z0=json.loads(a.source.read_bytes());profile=json.loads(Path(Z0['source']).read_bytes());Z=json.loads(Path(profile['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v
 source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)));want=len(seed)
 def dense(pair):return sum(pair[1]<<(i*dim[v])for i in pos(pair[0]))
 original={(t[u],t[v]):t[w]for t in seed};assert len(original)==want
 K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 # A390 certified all dyads in this linear span and its minimum cover.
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
 def redact(x):
  h=0
  while x:
   k=(x&-x).bit_length()-1
   if k not in B0:return None
   y,j=B0[k];x^=y;h^=j
  return h
 def residual(B,x):
  for k in sorted(B):
   if x>>k&1:x^=B[k][0]
  return x
 def flag(V):
  Q={0}
  for x in V:
   if x not in Q:Q|={x^y for y in Q}
  return tuple(sorted(Q))
 def member(e1,e2):return e1[0]==e2[0] or e1[1]==e2[1]
 R=[];stat=Counter();witness=None; all_tests=0
 for zz in Z0['runs']:
  if a.only is not None and zz['candidate'] not in a.only:continue
  if time.monotonic()-start>a.seconds:break
  U=list(map(tuple,zz['extra_dyads']));assert U and all(q not in K for q in U);S=set(U);s=set(range(len(U)));index={e:i for i,e in enumerate(U)};E=[{j for j,t in enumerate(U)if not member(t,p)}for p in U];
  if zz['status']!='complete':stat['not-closed-coset']+=1;R.append(dict(candidate=zz['candidate'],status='not-closed-coset'));continue
  dominant=[j for j in s if not E[j]]
  if dominant:
   stat['dominance']+=1;R.append(dict(candidate=zz['candidate'],new_dyads=len(U),status='dominance',anchors=[U[j]for j in dominant]));continue
  t0=time.monotonic();YY=[dense(q)for q in U];assert redact(YY[0]) is None
  M=set()
  for y in YY[1:]:
   h=redact(y^YY[0]);assert h is not None
   M.update(root(j)for j in pos(h))
  ids=sorted({j for c in M for j in components[c]});P=[P0[j]for j in ids]+U;Y=[Y0[j]for j in ids]+YY;C=list(range(len(ids),len(P)));t=sum(p in original for p in P);T=[0]*dim[w]
  for j,k in enumerate(P):
   for i in pos(original.get(k,0)):T[i]^=Y[j]
  H={}
  for x in T:add(H,x,0)
  r=len(H);q=t-1-r;local_modes=[]
  for ax in (u,v):
   rr=3-ax-w;R0=[0]*dim[ax]
   for k0 in seed:
    if (k0[u],k0[v]) in P:
     d0=sum(k0[w]<<(dim[w]*j)for j in pos(k0[rr]))
     for j in pos(k0[ax]):R0[j]^=d0
   B1={};
   for x in R0:add(B1,x,0)
   local_modes.append(len(B1))
  status='complete';cores=set();uniq=set();visited=set();trials=0;skips=Counter();checks=0
  if max(local_modes)>=t:status='other-mode-flattening'
  elif q<1:status='quotient-flattening'
  else:
   F=defaultdict(list);label=[residual(H,x)for x in Y];
   for i,x in enumerate(label):F[x].append(i)
   occupation=sorted(set(F)-{0})
   nontrivial=[]
   for i,p0 in enumerate(U):
    for j in sorted(k for k in E[i] if k>i):
     q0=U[j];anchors=[index[z]for z in ((p0[0],q0[1]),(q0[0],p0[1])) if z in S]
     if not anchors:cores.add((i,j));continue
     if len(anchors)==1:
      cores.update(tuple(sorted({i,j,k}))for k in E[anchors[0]]);continue
     e0,e1=map(E.__getitem__,anchors);cores.update(tuple(sorted({i,j,k}))for k in e0&e1)
     cores.update(tuple(sorted({i,j,k,l}))for k in e0-e1 for l in e1-e0)
   for V in sorted(cores,key=lambda q:(len(q),q)):
    checks+=1
    if checks%256==0 and (time.monotonic()-t0>a.case_seconds or time.monotonic()-start>a.seconds):status='incomplete-limit';break
    if any(v0 in uniq for k in range(2,len(V))for v0 in combinations(V,k)):continue
    uniq.add(V)
    if any(member(U[i],U[j])for i,j in combinations(V,2)):skips['matching-core']+=1;continue
    G={}
    for j in V:add(G,YY[j],0)
    if len(G)<len(V):skips['dependent-core']+=1;continue
    P0C=flag(label[len(ids)+j]for j in V);q0=len(P0C).bit_length()-1
    if q0>q:skips['core-projection-too-large']+=1;continue
    nontrivial.append(P0C)
   if a.export:
    FX=a.out.with_name(a.out.stem+'-%03d-export.json'%zz['candidate']);
    with FX.open('x')as fp:json.dump(dict(candidate=zz['candidate'],pair=Z['pair'],n=n,dims=dim,source=str(a.source),pairs=P,dyads=list(map(hex,Y)),target_slices=list(map(hex,T)),labels=list(map(hex,label)),core_flags=[list(map(hex,V))for V in sorted(set(nontrivial))],target_rank=r,slots=t,merged_component_ids=sorted(M),local_modes=local_modes,quotient_dim=q,exterior_start=len(ids),baseline_terms=[list(k0)for k0 in seed if (k0[u],k0[v]) in P]),fp,separators=(',',':'));fp.write('\n')
    status='exported'
   for P0C in set(nontrivial):
    if status!='complete':break
    rem=q-(len(P0C).bit_length()-1)
    V0=set(P0C);extension=[x for x in occupation if x not in V0]
    for S0 in combinations(extension,rem):
     trials+=1
     if trials%128==0 and (trials+all_tests>a.tests or time.monotonic()-t0>a.case_seconds or time.monotonic()-start>a.seconds):status='incomplete-limit';break
     C0=flag(P0C+S0)
     if len(C0)!=(1<<q)or C0 in visited:continue
     visited.add(C0);V1=[j for k in C0 for j in F.get(k,[])];
     if len(V1)<r+q:continue
     B={};
     for j in V1:add(B,Y[j],1<<j)
     if len(B)!=r+q:continue
     assert all(in_span(B,x)for x in T)
     wt={k:original[k]for j,k in enumerate(P0)if k in original and root(j)not in M};
     for wi,x0 in enumerate(T):
      x=x0;h=0
      while x:
       b,hh=B[(x&-x).bit_length()-1];x^=b;h^=hh;
      for j in pos(h):wt[P[j]]=wt.get(P[j],0)^(1<<wi)
     tt=[];vv=[0]*dim[w];zz0=[0]*dim[w]
     for k,g in wt.items():
      if g:
       z=[0]*3;z[u],z[v]=k;z[w]=g;tt.append(z)
       for i in pos(g):vv[i]^=dense(k)
     for z in seed:
      for i in pos(z[w]):zz0[i]^=dense((z[u],z[v]))
     assert vv==zz0 and len(tt)<want
     f=a.out.with_name(a.out.stem+'-BINARY-RANK312.json');
     with f.open('x')as fp:json.dump(dict(n=n,m=len(tt),**{c:[[z[i]>>j&1 for j in range(dim[i])]for z in tt]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
     witness=dict(path=str(f),rank=len(tt),candidate=zz['candidate']);status='short-cover';break
  all_tests+=trials;stat[status]+=1;rec=dict(candidate=zz['candidate'],new_dyads=len(U),merged_old_components=len(M),merged_component_ids=sorted(M),other_flattenings=local_modes,slots=t,target_rank=r,quotient_dim=q,raw_cores=len(cores),minimal_cores=len(uniq),core_skips=skips,extensions_tried=trials,unique_flags=len(visited),status=status,elapsed=time.monotonic()-t0);R.append(rec);print(rec,flush=True)
  if witness:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],base_dyads=len(K),base_rank=len(B0),summary=stat,tests=all_tests,runs=R,witness=witness,elapsed=time.monotonic()-start,scope='One saturated nonzero coset at a time. If an external rank-one anchor shares an axis with every exterior dyad used, replace those dyads by their differences to the anchor in S, because weights outside S sum to zero. A non-absorbable set has a size<=4 core, constructed from two disjoint bipartite edges and witnesses rejecting both cross-anchors. Dependent cores cannot occur in an independent cover. Only quotient flags containing a surviving core can support a strict improvement, enumerated exactly except explicit cutoffs.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
