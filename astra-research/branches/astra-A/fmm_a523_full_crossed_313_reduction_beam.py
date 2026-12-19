"""Full exact binary graph search from the first arithmetic-crossed macro-seam 313 scheme."""
from pathlib import Path
from itertools import product
import argparse,json,collections,time,random,heapq
from fmm_a384_dyad_dictionary_bruteforce_audit import read
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a519_targeted_three_residual_plus_seam import mod

def keys(z):return ((z[1],z[2]),(z[0],z[2]),(z[0],z[1]))

def setup(X):
 C=[{}for _ in range(3)];A=[collections.defaultdict(list)for _ in range(3)];
 for i,z in enumerate(X):
  for k,key in enumerate(keys(z)):
   assert key not in C[k];C[k][key]=z;A[k][z[k]].append(i)
 return C,A

def patch_base(S,C,i,j,Z):
 M=[D.copy()for D in C]
 def rm(x):
  for k,p in enumerate(keys(x)):del M[k][p]
 for k in (i,j):rm(S[k])
 edited=set();
 for x in Z:
  x=tuple(x)
  while all(x):
   K=keys(x);h=next((k for k,p in enumerate(K)if p in M[k]),None)
   if h is None:
    for k,p in enumerate(K):M[k][p]=x
    edited.add(x);break
   y=M[h][K[h]];rm(y);edited.discard(y);w=list(x);w[h]^=y[h];x=tuple(w)
 Y=tuple(sorted(M[0].values()));return Y,edited

def contacts(S,A,I,rr):
 C=[];old=set(I)
 for i in I:
  a=S[i]
  for j,b in enumerate(S):
   if j==i:continue
   for k in range(3):
    z=a[k]^b[k];K=A[k].get(z,());n=len(K)-int(i in K)-int(j in K)
    if n: C.append((n+int(j in old),rr.random(),i,j,k))
 C.sort(reverse=True)
 return C

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=10000);p.add_argument('--max-rank',type=int,default=314);p.add_argument('--maxplus',type=int,default=28);a=p.parse_args();rr=random.Random(523);S=tuple(sorted(next(iter(read(a.source)))));O=set(next(iter(read(a.base))));dims=(49,63,63);E=coeff(S,*dims);assert E==coeff(O,*dims) and len(S)==313;X=set(S);A0=X-O;P0=O-X;now=time.monotonic();W=[];idx=0;best=S;notes={};cnt=collections.Counter();alts=[];seen={S};edge=0
 def push(Q,F,h):
  nonlocal idx,best
  if Q in seen:return
  seen.add(Q);cnt[len(Q)]+=1
  if len(Q)<len(best):best=Q;notes.update(h=h);print('new rank',len(Q),h,flush=True)
  if len(Q)>a.max_rank or len(Q)<len(best):return
  idx+=1
  if len(Q)==313 and len(alts)<48 and len(set(Q)-X)>=2:alts.append((Q,h))
  p=len(P0-set(Q));heapq.heappush(W,(len(Q),-p,-len(F),rr.random(),idx,Q,F,h))
 W.append((len(S),-len(P0),-len(A0),0.,0,S,A0,[]));processed=0
 while W and processed<a.limit and time.monotonic()-now<a.seconds and len(best)>312:
  (_,_,_,_,_,Y,F,h)=heapq.heappop(W);processed+=1;C,A=setup(Y);In=[i for i,z in enumerate(Y)if z in F];
  if not In:continue
  flips=set();
  for i in In:
   for k in range(3):
    for j in A[k][Y[i][k]]:
     if i!=j:flips.add((min(i,j),max(i,j),k));
  for i,j,k in sorted(flips):
   for d0 in (0,1):
    Q,F0=patch_base(Y,C,i,j,mod(Y[i],Y[j],k,d0,False));push(Q,F0,h+[["flip",i,j,k,d0]]);edge+=1
    if len(best)<=312:break
   if len(best)<=312:break
  if len(best)<=312:break
  if len(Y)<a.max_rank and (processed<=8 or processed%8==0 or not W):
   for _,_,i,j,k in contacts(Y,A,In,rr)[:a.maxplus]:
    for d0 in (0,1):
     Q,F0=patch_base(Y,C,i,j,mod(Y[i],Y[j],k,d0,True));push(Q,F0,h+[["plus",i,j,k,d0]]);edge+=1
   # Process a few plausible cap states rather than endlessly postponing every detour behind rank-313 alternatives.
  if processed%24==0 and W and W[0][0]==313:
   k=next((i for i,v in enumerate(W)if v[0]==314),None)
   if k is not None:
    v=list(W[k]);v[0]=312.5;W[k]=tuple(v);heapq.heapify(W)
  if processed%300==0:print('step',processed,'states',len(seen),'queue',len(W),'rank',len(best),flush=True)
 Q=[(best,notes.get('h',[]))]+alts;R=[]
 for i,(X0,h)in enumerate(Q):
  assert coeff(X0,*dims)==E;R.append(dict(rank=len(X0),terms=X0,witness=h));
 if len(best)<313:
  f=a.out.with_name(a.out.stem+f'-RANK{len(best)}-BINARY.json');
  with f.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(best),**{c:[[zz[i]>>k&1 for k in range(dims[i])]for zz in best]for i,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
 else:f=None
 print('done',len(best),processed,len(seen),edge,'supported alternatives',len(alts),flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),counts=cnt,visited=len(seen),processed=processed,edges=edge,best=len(best),witness_path=str(f)if f else None,states=R,scope='Bounded whole-tensor exact F2 path from genuine rank313 macro+outer exchanges. Rank-neutral flips only by shared lines; targeted plus only if sum matches a separate full-scheme literal. Checked all saved states at actual 194481-coordinate target.'),fp,separators=(',',':'));fp.write('\n')
if __name__=='__main__':main()
