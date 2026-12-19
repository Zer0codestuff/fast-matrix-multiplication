"""Construct rank-preserving alternate bases in saturated dyad spans; feed their other pair directions forward."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import argparse,json,time,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=60);p.add_argument('--variants',type=int,default=12);p.add_argument('--augmentation',action='append',type=Path,default=[]);p.add_argument('--against',action='append',type=Path,default=[]);p.add_argument('--try-per-component',type=int,default=20);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v
 J=json.loads(Path(Z['source']).read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(Path(Z['source']))));want=len(seed)
 def dense(pair):return sum(pair[1]<<(i*dim[v])for i in pos(pair[0]))
 original={(t[u],t[v]):t[w]for t in seed};K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v]);
 K0=set(K)
 for f in (f'FMM-A386-dyad-two-component-closure-{Z["pair"]}-main.json',f'FMM-A388-dyad-full-span-{Z["pair"]}.json'):
  W=json.loads(Path(f).read_bytes());K.update(map(tuple,W['extra_dyads']))
 for f in a.augmentation:
  W=json.loads(f.read_bytes());assert W['pair']==Z['pair'];K.update(map(tuple,W['extra_dyads']))
 P=sorted(K,reverse=True);Y=[dense(k)for k in P];B={};D=list(range(len(P)))
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,x in enumerate(Y):
  h=add(B,x,1<<j)
  if h is not None:
   t=list(pos(h));r=root(t[0]);
   for q in t[1:]:D[root(q)]=r
 assert len(B)==Z['rank'];components=defaultdict(list)
 for j in range(len(P)):components[root(j)].append(j)
 def flag(V):
  F={0}
  for x in V:
   if x not in F:F|={x^y for y in F}
  return tuple(sorted(F))
 REF=[0]*dim[w];
 for q in seed:
  for i in pos(q[w]):REF[i]^=dense((q[u],q[v]))
 OTHER=[]
 for fp in a.against:
  W=json.loads(fp.read_bytes());j,k=map('uvw'.index,W['pair']);assert W['pair']!=Z['pair'];G=set()
  for f in W['sources']:
   for T0 in read(Path(f['file'])):G.update((t[j],t[k])for t in T0)
  B0={}
  for x,y in sorted(G):add(B0,sum(y<<(i*dim[k])for i in pos(x)),0)
  assert len(B0)==W['rank'];OTHER.append((W['pair'],j,k,B0))
 R=[];alternatives=[];C0=Counter();rng=random.Random(450)
 for cid,L in sorted(components.items(),key=lambda z:len(z[1])):
  if time.monotonic()-start>a.seconds*.75:break
  A=[j for j in L if P[j]in original];t=len(A);T=[0]*dim[w]
  for j in A:
   for i in pos(original[P[j]]):T[i]^=Y[j]
  H={}
  for y in T:add(H,y,0)
  r=len(H);q=t-r;
  if len(L)==t or q<0 or q>6:continue
  # Project away the target, keep shared full coordinate labels.
  piv=sorted(H);F=defaultdict(list);label={}
  for j in L:
   x=Y[j]
   for k in piv:
    if x>>k&1:x^=H[k][0]
   F[x].append(j);label[j]=x
  occ=sorted(set(F)-{0});I=sorted((j for j in L if j not in A),key=lambda j:(P[j] in K0,-len(F[label[j]]),j));rec=[];tried=0;counts=Counter();novel={j for j in I if P[j]not in K0}
  for fix in I[:a.try_per_component]:
   first=label[fix];depth=q-bool(first);
   if depth<0:continue
   caps=0
   for X in combinations([x for x in occ if x!=first],depth):
    caps+=1;tried+=1
    if caps>2400 or time.monotonic()-start>a.seconds*.8:break
    V=flag((first,)+X)
    if len(V)!=1<<q:continue
    cand=[j for i in V for j in F.get(i,[])];
    if len(cand)<t:continue
    C={};startcol=[fix]+[j for j in sorted(cand,key=lambda q:(q not in novel,q in A,q))if j!=fix];keep=[]
    for j in startcol:
     if add(C,Y[j],1<<j)is None:keep.append(j)
    if len(C)!=t:continue
    assert all(in_span(C,x)for x in T);W={}
    for i,x in enumerate(T):
     h=0
     while x:
      y,k=C[(x&-x).bit_length()-1];x^=y;h^=k
     for j in pos(h):W[j]=W.get(j,0)^(1<<i)
    assert len(W)==t and all(W.values());assert fix in W;key=tuple(sorted(W.items()));
    if all(key!=q0['key']for q0 in rec):
     m=dict(component=cid,active=t,target=r,bases=tuple(sorted(keep)),new_from_saturation=sum(j in novel for j in W),new_relative_to_seed=sum(j not in A for j in W),removed=sorted(A),key=key);rec.append(m)
    break
  if rec:
   rec.sort(key=lambda r:(-r['new_from_saturation'],-r['new_relative_to_seed'],r['bases']));R.append(dict(component=cid,slots=t,target_rank=r,cover_alternatives=len(rec),tried=tried,strongest={k:v for k,v in rec[0].items()if k!='key'}));alternatives.append(rec);C0['components-with-alternatives']+=1
 D0=[];signed=[]
 for it in range(a.variants if alternatives else 0):
  Other=[(h,i,j,B.copy())for h,i,j,B in OTHER]
  W0={i:original[p]for i,p in enumerate(P)if p in original};rows=[]
  for j,Q in enumerate(alternatives):
   if Other and it<=3:
    scored=[]
    for i0,o in enumerate(Q):
     s0=[];tmp=[]
     for count,(label,j0,k0,C0) in enumerate(Other):
      DB=C0.copy()
      for ix,g in o['key']:
       q=[0]*3;q[u],q[v]=P[ix];q[w]=g;add(DB,sum(q[k0]<<(z*dim[k0])for z in pos(q[j0])),0)
      g0=len(DB)-len(C0);s0.append(g0);tmp.append((label,j0,k0,DB))
     wt=s0[it-1] if it in (1,2)and it<=len(s0) else sum(s0);scored.append((wt,sum(s0),o['new_from_saturation'],o['new_relative_to_seed'],-i0,tmp))
    best=max(scored,key=lambda h:h[:5]);i=-best[4];Other=best[5]
   elif it==0:i=0
   elif it==1:i=len(Q)-1
   elif it==2:i=j%len(Q)
   else:i=rng.randrange(len(Q))
   item=Q[i];rows.append(item);
   for j0 in item['removed']:del W0[j0]
   W0.update(dict(item['key']))
  assert len(W0)==want
  TT=[];Y1=[0]*dim[w]
  for i,g in sorted(W0.items()):
   q=[0]*3;q[u],q[v]=P[i];q[w]=g;TT.append(tuple(q));
   for j in pos(g):Y1[j]^=Y[i]
  assert Y1==REF
  key=tuple(TT);
  if key in signed:continue
  signed.append(key);f=a.out.with_name(a.out.stem+f'-BINARY-RANK313-{it:02}.json');
  with f.open('x')as fp:json.dump(dict(n=n,m=len(TT),**{c:[[z[i]>>j&1 for j in range(dim[i])]for z in TT]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  D0.append(dict(path=str(f),rank=len(TT),other_dyads_changed={q:len(set((z[x],z[y])for z in TT)-set((z[x],z[y])for z in seed))for q,x,y in [('uv',0,1),('vw',1,2),('wu',2,0)]},new_atoms_from_saturation=sum(r['new_from_saturation']for r in rows),new_triplets=len(set(TT)-set(seed)),greedy_other_growth={h:len(V)-len(OTHER[i][3])for i,(h,j,k,V)in enumerate(Other)}if Other and it<=3 else None))
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],base_pair_rank=len(B),augmented_inputs=list(map(str,a.augmentation)),against=list(map(str,a.against)),resolved=R,variant_count=len(D0),variants=D0,elapsed=time.monotonic()-start,scope='Finite constructive optimal-cover search. Force novel dyads in rank-preserving quotient flats. Every saved 313-term alternative independently rebuilt for the full target, with unrestricted opposite words. These alternatives remain in the old span for one pair but may enlarge other pair spans. No integer-lift or rank<313 claim.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],components=len(R),variants=len(D0),first=D0[:1],elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
