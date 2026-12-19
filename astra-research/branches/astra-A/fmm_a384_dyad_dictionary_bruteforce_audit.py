"""Independent ambient-coordinate, exact subset audit of a dyad slice-cover catalogue."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import argparse,hashlib,json,math,time

def support(raw):return sum(1<<j for j,x in enumerate(raw) if int(x)%2)
def pos(x):
 while x:
  low=x&-x;yield low.bit_length()-1;x^=low

def add(B,x,h):
 while x:
  p=(x&-x).bit_length()-1
  if p not in B:B[p]=(x,h);return None
  y,k=B[p];x^=y;h^=k
 return h

def in_span(B,x):
 while x:
  p=(x&-x).bit_length()-1
  if p not in B:return False
  x^=B[p][0]
 return True

def read(f):
 z=json.loads(f.read_bytes())
 if 'genuine'in z:return (rec['scheme']for rec in z['genuine'])
 return [list(zip(*[[support(p)for p in z[k]]for k in 'uvw']))]

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--limit',type=int,default=2000000);p.add_argument('--seconds',type=int,default=25);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());p0,q0=map('uvw'.index,Z['pair']);r0=3-p0-q0
 source=Path(Z['source']);J=json.loads(source.read_bytes());n=J['n'];dim=[n[i]*n[(i+1)%3]for i in range(3)];seed=next(iter(read(source)));want=len(seed)
 def dense(pair):return sum(pair[1]<<(i*dim[q0])for i in pos(pair[0]))
 original={(t[p0],t[q0]):t[r0]for t in seed};assert len(original)==want
 K=set(original)
 for f in reversed(Z['sources']):
  for S in read(Path(f['file'])):
   assert len(S)==want
   K.update((t[p0],t[q0])for t in S if t[p0] and t[q0])
 for f in Z.get('augmentations',[]):
  A0=json.loads(Path(f['file']).read_bytes());assert A0['pair']==Z['pair'];K.update(map(tuple,A0['extra_dyads']))
 # Reverse lexicographic global ordering, including anchors; independent greedy pivots.
 P=sorted(K,reverse=True);Y=[dense(k)for k in P];B={};D=list(range(len(P)))
 def root(x):
  while x!=D[x]:x=D[x]
  return x
 for j,x in enumerate(Y):
  h=add(B,x,1<<j)
  if h is not None:
   t=list(pos(h));r=root(t[0]);
   for q in t[1:]:D[root(q)]=r
 assert len(Y)==Z['dictionary'] and len(B)==Z['rank']
 C=defaultdict(list)
 for j in range(len(P)):C[root(j)].append(j)
 A=[];outcome=Counter();candidates=0
 for L in C.values():
  t=sum(P[j] in original for j in L);dyads=[Y[j]for j in L];T=[0]*dim[r0]
  for j in L:
   for b in pos(original.get(P[j],0)):T[b]^=Y[j]
  H={}
  for x in T:add(H,x,0)
  r=len(H);M=sorted(T,key=int.bit_count,reverse=False);M=[x for x in M if x];E=tuple(y for y,_ in H.values());H1={}
  for x in dyads:add(H1,x,0)
  calls=0;status='flattening' if r==t else 'complete';wit=None
  if r!=t:
   needed=math.comb(len(L),t-1)
   if needed>a.limit-candidates:status='incomplete-limit'
   else:
    for C0 in combinations(dyads,t-1):
     calls+=1
     if calls%256==0 and time.monotonic()-start>a.seconds:status='incomplete-clock';break
     b={}
     for x in C0:add(b,x,0)
     if len(b)>=r and all(in_span(b,x)for x in E):
      status='short cover';wit=[hex(x)for x in C0];break
   candidates+=calls
  outcome[status]+=1;A.append(dict(size=len(L),rank=len(H1),target=r,baseline=t,checked=calls,status=status,witness=wit))
  if wit is not None:break
 assert sorted((c['cols'],c['cols']-c['nullity'],c['output_rank'],c['baseline'])for c in Z['components'])==sorted((c['size'],c['rank'],c['target'],c['baseline'])for c in A) or any(c['witness']for c in A)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),sha256=hashlib.sha256(a.source.read_bytes()).hexdigest(),pair=Z['pair'],dictionary=len(P),rank=len(B),summary=outcome,subsets_checked=candidates,components=A,elapsed=time.monotonic()-start,scope='Independent low-pivot ambient GF(2) elimination. If target rank is below the original active count in a component, exhaust every subset of one fewer original active count, checking each actual target slice basis vector is in its span. Any smaller set can be padded to cardinality tested. Projecting across matroid direct sums forces componentwise minima.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],column_count=len(P),exact_rank=len(B),summary=outcome,ambient_subsets=candidates,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
