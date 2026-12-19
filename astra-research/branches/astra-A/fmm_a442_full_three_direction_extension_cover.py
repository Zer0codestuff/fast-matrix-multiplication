"""Exact cover in full saturated three-dimensional exterior quotient extensions."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import argparse,json,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=45);p.add_argument('--per-case',type=float,default=1.5);p.add_argument('--only',nargs='*',type=int);p.add_argument('--export',action='store_true');a=p.parse_args();start=time.monotonic();Z0=json.loads(a.source.read_bytes());F=json.loads(Path(Z0['source']).read_bytes());K0=json.loads(Path(F['named_source']).read_bytes());Z=json.loads(Path(F['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v
 J=json.loads(Path(Z['source']).read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(Path(Z['source']))));want=len(seed)
 def dense(pair):return sum(pair[1]<<(i*dim[v])for i in pos(pair[0]))
 original={(t[u],t[v]):t[w]for t in seed};K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 for f in (f'FMM-A386-dyad-two-component-closure-{Z["pair"]}-main.json',f'FMM-A388-dyad-full-span-{Z["pair"]}.json'):
  W=json.loads(Path(f).read_bytes());K.update(map(tuple,W['extra_dyads']))
 old=sorted(K,reverse=True);Y0=[dense(k)for k in old];B0={};D=list(range(len(old)))
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,x in enumerate(Y0):
  h=add(B0,x,1<<j)
  if h is not None:
   t=list(pos(h));r=root(t[0]);
   for q in t[1:]:D[root(q)]=r
 assert len(B0)==Z['rank'];components=defaultdict(list)
 for j in range(len(old)):components[root(j)].append(j)
 def repr0(x):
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
 A={r['candidate']:list(map(tuple,r['extra_dyads']))for r in K0['runs']if r['status']=='complete'};index_grade={r['candidate']:int(r['old_residue'],16)for r in K0['runs']};C0={}
 for f in F['pair_sum_sources']:
  for r in json.loads(Path(f).read_bytes())['runs']:
   assert r['status']=='complete';C0[int(r['old_residue'],16)]=list(map(tuple,r['extra_dyads']))
 R=[];stats=Counter();witness=None;REF=[0]*dim[w]
 for q in seed:
  for i in pos(q[w]):REF[i]^=dense((q[u],q[v]))
 for rec in Z0['runs']:
  cand=rec['candidate'];
  if a.only is not None and cand not in a.only:continue
  if time.monotonic()-start>a.seconds:break
  if rec['status']!='complete':R.append(dict(candidate=cand,status='unclosed-third-class'));stats['unclosed-third-class']+=1;continue
  classes=[];orig=rec['origins'][0];assert len(orig)==3
  refs=[A[j][0]for j in orig];gr=[index_grade[j]for j in orig];base=[dense(x)for x in refs]
  for g in range(1,8):
   choose=list(pos(g));ge=0;ax=0
   for j in choose:ge^=gr[j];ax^=base[j]
   if len(choose)==1:ys=A[orig[choose[0]]]
   elif len(choose)==2:ys=C0[ge]
   else:ys=list(map(tuple,rec['extra_dyads']));assert ge==int(rec['old_residue'],16)
   classes.append((g,ax,ys))
  M=set();outer=[];grade_sizes=[]
  for g,ax,Q in classes:
   assert repr0(ax)is None;grade_sizes.append(len(Q))
   for y in Q:
    h=repr0(dense(y)^ax);assert h is not None;M.update(root(j)for j in pos(h));outer.append(y)
  assert len(set(outer))==len(outer)
  I=sorted({j for c in M for j in components[c]});P=[old[k]for k in I]+outer;Y=[Y0[k]for k in I]+list(map(dense,outer));T=[0]*dim[w];t=sum(old[k]in original for k in I)
  for k in I:
   for j0 in pos(original.get(old[k],0)):T[j0]^=Y0[k]
  H={}
  for x in T:add(H,x,0)
  r=len(H);q=t-1-r;status='complete';piv=sorted(H);labels=[];cases=0;seen=set();t0=time.monotonic();G=defaultdict(list)
  for i,x in enumerate(Y):
   for k in piv:
    if x>>k&1:x^=H[k][0]
   labels.append(x);G[x].append(i)
  if a.export:
   fp=a.out.with_name(a.out.stem+f'-{cand:02}-export.json')
   with fp.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],n=n,dims=dim,candidate=cand,origins=rec['origins'],pairs=P,dyads=list(map(hex,Y)),target_slices=list(map(hex,T)),target_rank=r,slots=t,merged_component_ids=sorted(M),labels=list(map(hex,labels)),coset_sizes=grade_sizes,exterior_start=len(I),baseline_terms=[list(k0)for k0 in seed if (k0[u],k0[v]) in P]),f,separators=(',',':'));f.write('\n')
   status='exported'
  elif q<0:status='flattening'
  elif q>7:status='high-dimensional-flag-open'
  else:
   occ=sorted(set(G)-{0})
   for J1 in combinations(occ,q):
    cases+=1
    if cases%128==0 and (time.monotonic()-t0>a.per_case or time.monotonic()-start>a.seconds):status='incomplete-limit';break
    V=flag(J1)
    if len(V)!=1<<q or V in seen:continue
    seen.add(V);E=[j for p0 in V for j in G.get(p0,[])];
    if len(E)<r+q:continue
    B={};
    for i in E:add(B,Y[i],1<<i)
    if len(B)!=r+q:continue
    assert all(in_span(B,x)for x in T)
    weights={old[j]:original[old[j]]for j in range(len(old))if old[j]in original and root(j)not in M};
    for wi,x0 in enumerate(T):
     x=x0;h=0
     while x:
      b,pp=B[(x&-x).bit_length()-1];x^=b;h^=pp
     for j in pos(h):weights[P[j]]=weights.get(P[j],0)^(1<<wi)
    O=[];slice_check=[0]*dim[w]
    for pair,g in weights.items():
     if g:
      z=[0]*3;z[u],z[v]=pair;z[w]=g;O.append(z)
      for j in pos(g):slice_check[j]^=dense(pair)
    assert slice_check==REF and len(O)<want
    f=a.out.with_name(a.out.stem+'-BINARY-RANK312.json');
    with f.open('x')as fp:json.dump(dict(n=n,m=len(O),**{c:[[z[i]>>j&1 for j in range(dim[i])]for z in O]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
    status='short-cover';witness=dict(path=str(f),candidate=cand,rank=len(O),origins=rec['origins']);break
  stats[status]+=1;D0=dict(candidate=cand,origins=rec['origins'],status=status,slots=t,target_rank=r,quotient_dim=q,quotient_classes=len(G),grade_sizes=grade_sizes,augmented_dyads=len(P),old_core_components=len(M),bases=cases,flags=len(seen),elapsed=time.monotonic()-t0);R.append(D0);print(D0,flush=True)
  if witness:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],summary=stats,cases=R,witness=witness,elapsed=time.monotonic()-start,scope='Exact cover of the union of all eight saturated affine classes in a nominated three-dimensional extension. Derive which base components can merge by expressing each exterior atom relative to the three independent grade representatives; untouched exact A390 components retain their lower bounds. No mandatory use of any external class. Short covers independently expanded against the full tensor; incomplete searches are not counted.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],summary=stats,witness=witness,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
