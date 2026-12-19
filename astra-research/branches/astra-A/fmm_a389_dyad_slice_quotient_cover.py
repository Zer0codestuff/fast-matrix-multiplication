"""Exact ambient dictionary cover using quotient-flag enumeration, and witness reconstruction."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import argparse,hashlib,json,math,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--augmentation',action='append',type=Path,default=[]);p.add_argument('--limit',type=int,default=3000000);p.add_argument('--seconds',type=int,default=32);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());u,v=map('uvw'.index,Z['pair']);w=3-u-v
 source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)));want=len(seed)
 def dense(pair):return sum(pair[1]<<(i*dim[v])for i in pos(pair[0]))
 original={(t[u],t[v]):t[w]for t in seed};assert len(original)==want
 K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):K.update((t[u],t[v])for t in S if t[u] and t[v])
 source_add=[Path(f['file']) for f in Z.get('augmentations',[])]+a.augmentation
 for f in source_add:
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
 C=defaultdict(list)
 for j in range(len(P)):C[root(j)].append(j)
 A=[];outcome=Counter();candidates=0;witness=None
 for k,L in sorted(C.items(),key=lambda z:len(z[1])):
  t=sum(P[j] in original for j in L);T=[0]*dim[w]
  for j in L:
   for b in pos(original.get(P[j],0)):T[b]^=Y[j]
  H={}
  for x in T:add(H,x,0)
  r=len(H);E=tuple(y for y,_ in H.values());H1={}
  for j in L:add(H1,Y[j],0)
  def residue(x):
   for j in pivots:
    if (x>>j)&1:x^=H[j][0]
   return x
  calls=0;visited=0;status='flattening' if r==t else 'complete';wit=None;labels=0;q=t-1-r;theoretical=0;checked=set()
  if r!=t and q>7:status='incomplete-high-dimensional'
  elif r!=t:
   pmax=len(H1)-r;assert 0<=q<pmax;pivots=sorted(H);F=defaultdict(list)
   for j in L:F[residue(Y[j])].append(j)
   I=sorted(set(F)-{0});labels=len(I);theoretical=math.comb(labels,q);local_start=time.monotonic()
   for S in combinations(I,q):
    visited+=1
    if visited%128==0 and (candidates+visited>a.limit or time.monotonic()-start>a.seconds):status='incomplete-limit';break
    V={0};flag=True
    for z in S:
     if z in V:flag=False;break
     V|={z^x for x in V}
    if not flag:continue
    J0=tuple(sorted(V));
    if J0 in checked:continue
    checked.add(J0);calls+=1
    if sum(len(F.get(iv,()))for iv in J0)<r+q:continue
    R={};JJ=[]
    for c in J0:
     for j in F.get(c,[]):
      if add(R,Y[j],1<<j) is None:JJ.append(j)
    assert len(R)<=r+q
    if len(R)!=r+q:continue
    assert all(in_span(R,x)for x in E)
    Z0={j:original[P[j]]for j in range(len(P))if P[j]in original and root(j)!=k};
    for wi,x0 in enumerate(T):
     x=x0;h=0
     while x:
      b,pp=R[(x&-x).bit_length()-1];x^=b;h^=pp
     for j in pos(h):Z0[j]=Z0.get(j,0)^(1<<wi)
    WQ=[0]*dim[w];TT=[]
    for j,g in Z0.items():
     if g:
      t0=[0]*3;t0[u],t0[v]=P[j];t0[w]=g;TT.append(t0)
      for i in pos(g):WQ[i]^=Y[j]
    REF=[0]*dim[w]
    for q0 in seed:
     for i in pos(q0[w]):REF[i]^=dense((q0[u],q0[v]))
    assert REF==WQ and len(TT)<want
    fp=a.out.with_name(a.out.stem+'-BINARY-RANK312.json');
    with fp.open('x')as f:json.dump(dict(n=n,m=len(TT),**{c:[[z[i]>>j&1 for j in range(dim[i])]for z in TT]for i,c in enumerate('uvw')}),f,separators=(',',':'));f.write('\n')
    wit=dict(path=str(fp),rank=len(TT),component=k,quotient_vectors=list(map(hex,J0)));witness=wit;status='short-cover';break
   candidates+=visited
  outcome[status]+=1;A.append(dict(size=len(L),rank=len(H1),target=r,baseline=t,quotient_dim_tested=q,quotient_labels=labels,bases_possible=theoretical,bases_visited=visited,unique_flags_checked=calls,status=status,witness=wit))
  if wit is not None:break
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),sha256=hashlib.sha256(a.source.read_bytes()).hexdigest(),pair=Z['pair'],augmentations=list(map(str,source_add)),dictionary=len(P),rank=len(B),summary=outcome,witness=witness,quotient_bases_visited=candidates,components=A,elapsed=time.monotonic()-start,scope='For a component with target dimension r and incumbent t, a t−1 cover has projected span dimension ≤q=t−1−r modulo target. Extend the projected span to dimension q using occupied quotient labels. All q-spaces with such bases are enumerated. The full lift of a q-space contains the target iff its rank is r+q; then choose any dictionary basis of the lift. Exact target equality independently checked on positive results.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],dictionary=len(P),span_rank=len(B),summary=outcome,bases=candidates,witness=witness,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
