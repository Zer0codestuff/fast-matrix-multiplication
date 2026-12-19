"""Exact cover in full saturated two-dimensional exterior quotient extensions."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
import argparse,json,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=45);p.add_argument('--per-case',type=float,default=1.5);p.add_argument('--only',nargs='*',type=int);p.add_argument('--export',action='store_true');a=p.parse_args();start=time.monotonic();Z0=json.loads(a.source.read_bytes());F=json.loads(Path(Z0['source']).read_bytes());K0=json.loads(Path(F['named_coset_source']).read_bytes());Z=json.loads(Path(F['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v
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
 A={r['candidate']:list(map(tuple,r['extra_dyads']))for r in K0['runs']if r['status']=='complete'};R=[];stats=Counter();witness=None;REF=[0]*dim[w]
 for q in seed:
  for i in pos(q[w]):REF[i]^=dense((q[u],q[v]))
 for rec in Z0['runs']:
  cand=rec['candidate'];
  if a.only is not None and cand not in a.only:continue
  if time.monotonic()-start>a.seconds:break
  if rec['status']!='complete':R.append(dict(candidate=cand,status='unclosed-third-class'));stats['unclosed-third-class']+=1;continue
  F=rec['origins'][0];J0=A[F[0]];J1=A[F[1]];J2=list(map(tuple,rec['extra_dyads']))
  if not J2:R.append(dict(candidate=cand,origins=rec['origins'],status='third-empty-prior-pair-proof'));stats['third-empty-prior-pair-proof']+=1;continue
  Y1=[dense(k)for k in J0];Y2=[dense(k)for k in J1];Y3=[dense(k)for k in J2];base=Y1[0]^Y2[0]^Y3[0];assert all(repr0(x[0]) is None for x in (Y1,Y2,Y3));assert repr0(base)is not None
  M=set()
  for x in (Y1,Y2,Y3):
   for y in x[1:]:
    z=repr0(y^x[0]);assert z is not None;M.update(root(j)for j in pos(z))
  M.update(root(j)for j in pos(repr0(base)))
  I=sorted({j for c in M for j in components[c]});P=[old[k]for k in I]+J0+J1+J2;Y=[Y0[k]for k in I]+Y1+Y2+Y3;T=[0]*dim[w];t=sum(old[k]in original for k in I)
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
   with fp.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],n=n,dims=dim,candidate=cand,origins=rec['origins'],pairs=P,dyads=list(map(hex,Y)),target_slices=list(map(hex,T)),target_rank=r,slots=t,merged_component_ids=sorted(M),labels=list(map(hex,labels)),coset_sizes=[len(Y1),len(Y2),len(Y3)],exterior_start=len(I),baseline_terms=[list(k0)for k0 in seed if (k0[u],k0[v]) in P]),f,separators=(',',':'));f.write('\n')
   status='exported'
  elif q<0:status='flattening'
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
  stats[status]+=1;D0=dict(candidate=cand,origins=rec['origins'],status=status,slots=t,target_rank=r,quotient_dim=q,quotient_classes=len(G),augmented_dyads=len(P),old_core_components=len(M),bases=cases,flags=len(seen),elapsed=time.monotonic()-t0);R.append(D0);print(D0,flush=True)
  if witness:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),pair=Z['pair'],summary=stats,cases=R,witness=witness,elapsed=time.monotonic()-start,scope='Saturated two-dimensional exterior extension has exactly four affine classes. Test the full union without requiring all three external cosets to be used. Only one original component group can merge via the two common exterior directions and their cross-coset relation; all other saturated components keep the A390 lower bound. Exact quotient flags in merged component or explicit cutoff. Empty third classes use the prior exact named-pair proof. Any positive reexpands the full tensor before being accepted.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],summary=stats,witness=witness,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
