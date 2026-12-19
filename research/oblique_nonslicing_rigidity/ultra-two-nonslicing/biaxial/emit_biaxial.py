"""Sparse exact coefficient emitter for the cyclic-bucket hyperplane construction."""
from pathlib import Path
from itertools import permutations
from fractions import Fraction as Q
from collections import defaultdict
import gzip,sys,hashlib,json
sys.path.insert(0,str(Path(__file__).parent.parent/'coded-evidence'))
from emit_three import orient

def left_inv(A):
 c=len(A[0]);r=len(A);T=[[Q(x) for x in l]+[Q(int(i==j)) for j in range(r)]for i,l in enumerate(A)]
 for i in range(c):
  j=next(j for j in range(i,r) if T[j][i]);T[i],T[j]=T[j],T[i];s=T[i][i];T[i]=[x/s for x in T[i]]
  for j in range(r):
   if j!=i and (s:=T[j][i]):T[j]=[x-s*y for x,y in zip(T[j],T[i])]
 D=[l[c:]for l in T[:c]];assert all(sum(D[i][j]*A[j][k]for j in range(r))==int(i==k) for i in range(c)for k in range(c));assert all(z.denominator==1 for l in D for z in l)
 return [list(map(int,l))for l in D]

def make(a,L,r):
 p=L-1;m=L*a-r;assert L>=3 and a<=r and 2*r<=L*a<=p*r
 buckets=[list(range(i,L*a,r))for i in range(r)];assert all(2<=len(z)<=p and len({x//a for x in z})==len(z) for z in buckets)
 U={};W=[([{j:1} for j in range(p)if j!=i] if i<p else [{j:1,p-1:-1}for j in range(p-1)])for i in range(L)];D={};nextrow=0
 for q in buckets:
  # The first slot is inferred as minus the others. All other slots are physical rows.
  for j,x in enumerate(q[1:]):U[x]={nextrow+j:1}
  U[q[0]]={nextrow+j:-1 for j in range(len(q)-1)};ids=[(x,d)for x in q for d in range(p-1)];A=[]
  cols=[(i,j)for i in range(nextrow,nextrow+len(q)-1)for j in range(p)]
  for x,d in ids:A.append([U[x].get(i,0)*W[x//a][d].get(j,0)for i,j in cols]);D[x,d]={}
  rows=left_inv(A)
  for (i,j),z in zip(cols,rows):
   for pos,val in enumerate(z):
    if val:D[ids[pos]][i,j]=val
  nextrow+=len(q)-1
 assert nextrow==m
 return m,p,U,W,D

def emit(src,dst,a,s,b,L,r,*swap):
 m,p,U,W,D=make(a,L,r);oldwant=(a,s,(p-1)*b);target=(m,s,p*b);q=(p-1)*b;H=hashlib.sha256();T=[]
 with gzip.open(src,'rt')as f:
  _,x,y,z,rank=f.readline().split();old=tuple(map(int,(x,y,z)));rank=int(rank)
  for l in f:
   it=iter(map(int,l.split()));n=next(it);d=next(it);vs=[{next(it):next(it)for _ in range(next(it))}for _ in range(3)];assert next(it,None) is None;T.append((n,d,*orient(old,oldwant,vs)))
 assert len(T)==rank
 def rowperm(i,u):
  if swap and i==swap[0]:return swap[2] if u==swap[1] else swap[1] if u==swap[2] else u
  return u
 def good_output(i,L0):
  L2=defaultdict(int)
  for t,vv in L0.items():
   c,aa=divmod(t,a);c,off=divmod(c,b)
   for (i0,k0),x in D[i*a+rowperm(i,aa),c].items():L2[(k0*b+off)*m+i0]+=vv*x
  return {x:v for x,v in L2.items() if v}
 has_redundancy=any(not x for x in D.values());active=sum(bool(good_output(i,t[-1])) for i in range(L) for t in T) if has_redundancy else L*rank
 def wr(g,l):bb=(l+'\n').encode();H.update(bb);g.write(bb)
 def enc(X):R=sorted((i,w)for i,w in X.items()if w);assert R;return ' '.join(map(str,[len(R),*(x for z in R for x in z)]))
 with dst.open('wb')as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0,compresslevel=6)as g:
  wr(g,'FMMQ1 %d %d %d %d'%(*target,active))
  for i in range(L):
   for n,d,u,v,o in T:
    l2=good_output(i,o)
    if not l2:continue
    l0,l1=defaultdict(int),defaultdict(int)
    for t,vv in u.items():
     aa,j=divmod(t,s)
     for m0,x in U[i*a+rowperm(i,aa)].items():l0[m0*s+j]+=vv*x
    for t,vv in v.items():
     j,c=divmod(t,q);c,off=divmod(c,b)
     for c0,x in W[i][c].items():l1[j*p*b+c0*b+off]+=vv*x
    wr(g,f'{n} {d} {enc(l0)} {enc(l1)} {enc(l2)}')
 return dict(target=target,rank=active,charged_before_output_pruning=L*rank,one_seed_row_swap=list(swap),sha256_raw=H.hexdigest(),max_decoder_coeff=max(abs(a)for B in D.values()for a in B.values()),topology={'calls':L,'basis_slots_per_call':a,'relations':r,'right_block_width':b})
if __name__=='__main__':print(json.dumps(emit(Path(sys.argv[1]),Path(sys.argv[2]),*map(int,sys.argv[3:])),indent=2))
