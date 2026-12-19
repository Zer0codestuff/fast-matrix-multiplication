"""Characteristic-three replay and strengthened all-rational color-frame barrier, when obtained."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import argparse,json,collections,subprocess
from fmm_a510_collapsed_rank55_macro_lifting_gap import read_mpl,primitive

def elim(A,p=3):
 B={}
 for x in A:
  x=red(x,B,p);i=next((i for i,t in enumerate(x)if t),None)
  if i is not None:t=pow(x[i],-1,p);B[i]=[t*z%p for z in x]
 return B

def red(x,B,p=3):
 a=[v%p for v in x]
 for i,b in sorted(B.items()):
  if a[i]:m=a[i];a=[(x-m*y)%p for x,y in zip(a,b)]
 return a

def sat3(T):
 A=[[u0*w0 for w0 in primitive(w)for u0 in primitive(u)]for u,v,w in T];steps=0
 while True:
  B={};C={};t=None
  for j,x0 in enumerate(A):
   x=[z%3 for z in x0];v=[int(i==j)for i in range(len(A))]
   for i in sorted(B):
    if x[i]:m=x[i];x=[(a-m*b)%3 for a,b in zip(x,B[i])];v=[(a-m*b)%3 for a,b in zip(v,C[i])]
   i=next((i for i,z in enumerate(x)if z),None)
   if i is None:t=(j,v);break
   a=pow(x[i],-1,3);B[i]=[a*y%3 for y in x];C[i]=[a*y%3 for y in v];
  if t is None:return A,steps,B
  j,v=t;assert v[j]==1;w=[sum((c-3 if c==2 else c)*x[k]for c,x in zip(v,A))for k in range(576)];assert not any(x%3 for x in w)and any(w);A[j]=[x//3 for x in w];steps+=1;assert steps<150

def pack(x):return (sum(1<<j for j,z in enumerate(x)if z==1),sum(1<<j for j,z in enumerate(x)if z==2))
def unpack(A):return tuple((A[0]>>j&1)+2*(A[1]>>j&1)for j in range(64))
def norm(x):
 v=next((a for a in x if a),1);return tuple(a*v%3 for a in x)
I=tuple(int(j%9==0)for j in range(64));
def sc(a,x):return tuple(a*z%3 for z in x)
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def mul(A,B):return tuple(sum(A[8*k+i]*B[8*j+k]for k in range(8))%3 for j,i in product(range(8),repeat=2))
def powm(A,k):
 P=I
 while k:
  if k&1:P=mul(P,A)
  k//=2;A=mul(A,A)
 return P

def matrix_rank(A):return len(elim([A[8*i:8*i+8]for i in range(8)]))
@lru_cache(None)
def spec(A):
 P=tuple(add(I,sc(-1,powm(add(A,sc(-a,I)),18)))for a in range(3));
 if any(mul(x,x)!=x for x in P)or add(add(P[0],P[1]),P[2])!=I:return None
 R=tuple(sorted(matrix_rank(x)for x in P));
 if R not in ((0,0,8),(0,4,4),(2,2,4)):return None
 return P

def joint(A,B):
 P,Q=spec(A),spec(B);L=[]
 for (i,p),(j,q) in product(enumerate(P),enumerate(Q)):
  r=matrix_rank(mul(p,q));
  if r%2:return False
  L.extend([(i,j)]*(r//2));
 if len(L)!=4:return False
 return any(all((L[0][t]+L[i][t]-L[j][t]-L[k][t])%3==0 for t in range(2))for i,j,k in [(1,2,3),(2,1,3),(3,1,2)])

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();T=read_mpl(a.source);A,st,B=sat3(T);assert len(B)==55
 H=[[red([int(m==(8*j+t)*24+(8*i+s))for m in range(576)],B)for i,j in product(range(3),repeat=2)]for t,s in product(range(8),repeat=2)];
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(576,file=fp);
  for row in H:
   for x in row:print(*x,file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a515_ternary_outer_fiber_census'],stdin=fp,capture_output=True,text=True,timeout=125,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);L=r.stdout.splitlines();meta=tuple(map(int,L[0].split()[1:]));assert meta[0]==9841;C={unpack(tuple(map(int,q.split()[1:3]))):int(q.split()[3])for q in L if q.startswith('P ')};assert len(C)==meta[2];D={};
 for p,c in C.items():
  d=1
  while (3**d-1)//2<c:d+=1
  assert (3**d-1)//2==c;D[p]=9-d
 E={p for p in C if spec(p)is not None};S0={p for p in E if D[p]<=8};seen=set();checked=collections.Counter();best=None;W=[];
 def FC(P):
  R=[[0]*576 for _ in range(9)];
  for i,t in enumerate(P):
   if t:
    for j in range(9):R[j]=[(x+t*y)%3 for x,y in zip(R[j],H[i][j])]
  return R
 for p,q in combinations(sorted(E-{I}),2):
  S={norm(add(add(sc(a,I),sc(b,p)),sc(c,q)))for a,b,c in product(range(3),repeat=3)if (a,b,c)!=(0,0,0)};
  if len(S)!=13 or frozenset(S)in seen:continue
  seen.add(frozenset(S));
  if not S<=E:checked['color_spectrum_or_rk8']+=1;continue
  if mul(p,q)!=mul(q,p):checked['noncommuting']+=1;continue
  if not joint(p,q):checked['wrong_joint_mult']+=1;continue
  r0=len(elim(FC(p)+FC(q)));checked['joint_pass']+=1
  if best is None or r0<best:best=r0;W=[]
  if r0==best and len(W)<8:W.append((pack(p),pack(q),r0))
 print('mod3',meta,'spectral',len(E),'checked',checked,'lower',9 if best is None else min(9,best),flush=True);
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),pair_rank=55,saturation_steps=st,census=meta,outer_kernel_dim=[tuple(map(int,l.split()[1:]))for l in L if l.startswith('DIM ')],spectral_colors=len(E),spectral_rank_hist=sorted(collections.Counter(D[x]for x in E).items()),candidate_stats=checked,best=best,certified_q_residue_lower_bound=9 if best is None else min(9,best),nearby=W,scope='Independent F3 reduction of all Q internal frames by p-local saturation. Common color plane reductions contain identity, commute, and have joint spectra obtained from an affine parallelogram of four sites with multiplicity two. All projective outer fibers enumerated in the compiled code. Rank≥9 colors absent from this census do not justify bounds above 9.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
