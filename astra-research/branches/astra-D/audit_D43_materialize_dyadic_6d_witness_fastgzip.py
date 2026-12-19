"""Strict three-level witness with a non-coordinate dyadic 6D gauge, using explicit leaves only."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from collections import defaultdict, Counter
from sympy import Matrix,eye
from functools import lru_cache as memo
from math import prod,gcd
import json,gzip,sys,hashlib,time,shutil,os
from audit_D41_public_leaf_export import normal,encode
from audit_D38_multilevel_outer_flags import read_atom,E,D0

CACHE=Path('D43-public-leaf-cache')
DB={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
CAT=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
ORLY={Path(U['path']).name:U for U in json.loads((D0.parents[2]/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']}
def check(Q,A):
 C=defaultdict(F)
 for w,U in A:
    for (a,x),(b,y),(c,z)in product(*U):C[a,b,c]+=w*x*y*z
 assert {k:v for k,v in C.items()if v}=={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
@memo(None)
def atom(file):
 U=DB[file];Q=tuple(U['format']);T=read_atom(Q,U)
 O=[]
 for R in T:
    S=[];W=F(1)
    for M in R:
      u,v=normal([(j,F(str(a)))for j,a in enumerate(M)if a]);W*=u;S.append(v)
    O.append((W,tuple(S)))
 check(Q,O);assert len(O)==U['rank'];return Q,O
@memo(None)
def public(P):
 p=CACHE/P;raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==ORLY[P]['sha256']
 J=json.loads(raw);Q=tuple(J['n']);O=[]
 for t in range(J['m']):
    w=F(1);V=[]
    for j in 'uvw':
      z=J[j+'_sparse'][str(t)];u,y=normal([(i,F(v))for i,v in zip(z['i'],z['c'],strict=True)])
      assert u;w*=u;V.append(y)
    O.append((w,tuple(V)))
 return Q,O
def orient(T,K):
 Q,A=T
 pi=next(p for p in permutations(range(3))if tuple(Q[i]for i in p)==K);O=[]
 for w,U in A:
    S=[]
    for j,a in enumerate(pi):
      b=pi[(j+1)%3]
      if (a+1)%3==b:Y=U[a]
      else:Y=tuple(sorted(((p%Q[a])*Q[b]+p//Q[a],v)for p,v in U[b]))
      S.append(Y)
    O.append((w,tuple(S)))
 return K,O
def kron(F,G):
 A,U=F;B,V=G;H=tuple(a*b for a,b in zip(A,B,strict=True));O=[]
 for (w,X),(u,Y)in product(U,V):
   Z=[]
   for j in range(3):
     k=(j+1)%3;d={}
     for (i0,a),(j0,b)in product(X[j],Y[j]):
       i0,h0=divmod(i0,A[k]);j0,l0=divmod(j0,B[k]);t=(i0*B[j]+j0)*H[k]+h0*B[k]+l0
       assert t not in d;d[t]=a*b
     Z.append(tuple(sorted(d.items())))
   O.append((w*u,tuple(Z)))
 return H,O

def outer_mats(file,p,G):
 Q=tuple(DB[file]['format']);R=tuple(Q[a]for a in p);T=read_atom(Q,DB[file]);P=[None]*3
 for j,a in enumerate(p):P[a]=Matrix(G[j])
 I=[Z.inv()for Z in P];O=[]
 for Z in T:
   M=[I[j]*Z[j]*P[(j+1)%3]for j in range(3)];S=[];w=F(1)
   for a,b in zip(p,p[1:]+p[:1],strict=True):
      V=M[a]if (a+1)%3==b else M[b].T
      h,Y=normal([(i,F(str(x)))for i,x in enumerate(V)if x]);w*=h;S.append(Y)
   assert w;O.append((w,tuple(S)))
 check(R,O)
 return R,O

def composed(R,T,P,selector):
 D=tuple(map(sum,P));off=[list(accumulate((0,*x)))for x in P]
 for s,(w,V)in enumerate(T):
    U=[tuple((i//R[(j+1)%3],i%R[(j+1)%3],z)for i,z in X)for j,X in enumerate(V)]
    K=tuple(min(max(P[j][a]for a,b,c in U[j]),max(P[j][b]for a,b,c in U[(j-1)%3]))for j in range(3))
    L,Z=selector(K);assert L==K
    M=[]
    for j in range(3):
      k=(j+1)%3
      M.append([tuple(((off[j][a]+i)*D[k]+off[k][b]+h,c)for a,b,c in U[j]if i<P[j][a]and h<P[k][b])for i,h in product(range(K[j]),range(K[k]))])
    for h,V1 in Z:
       vv=w*h;U1=[]
       for j,X in enumerate(V1):
          Z=sorted((q,z*c)for i,z in X for q,c in M[j][i])
          if not Z:break
          assert all(Z[i-1][0]<Z[i][0]for i in range(1,len(Z)))
          r=gcd(*(z for q,z in Z));r=r if Z[0][1]>0 else -r
          vv*=r;U1.append(tuple((q,z//r)for q,z in Z))
       if len(U1)==3:yield s,K,len(Z),vv,tuple(U1)
@memo(None)
def leaf(K):
 h=tuple(sorted(K));P0={
 (9,15,17):'9x15x17-r1380.json',(9,16,17):'9x16x17-r1471.json',
 (9,16,18):'9x16x18-r1501.json',(9,17,18):'9x17x18-r1564.json',
 }
 T=None
 if h in P0:T=public(P0[h])
 elif h in ((9,15,18),(9,18,18)):
   A=atom('known/section6/3x3x6-r40-smirnov13-d246191.json')
   if h==(9,15,18):B=atom('known/section5/3x3x5-r36-perminov_c178_ZT-7a05540.json');T=kron(A,orient(B,(3,5,3)))
   else:T=kron(A,orient(A,(3,6,3)))
 elif h in ((8,16,17),(8,16,18)):
   inc=h[2]-16;J=CAT[21]
   M=J['flags'][2][inc];_,g=max(M,key=lambda pair:pair[0].bit_count())
   R,U=outer_mats(J['source']['file'],(0,1,2),[eye(4).tolist(),eye(4).tolist(),g])
   P=[(2,2,2,2),(4,4,4,4),(5,)*inc+(4,)*(4-inc)]
   def small(K0):
      return orient(atom({4:'constructed/section4/2x4x4-r26-hk71-8cad2d9.json',5:'known/section5/2x4x5-r32-alphaevolve-6216e15.json'}[K0[2]]),K0)
   V=[(w,Q)for s,k,r,w,Q in composed(R,U,P,small)]
   assert len(V)==(1344 if inc==1 else 1434),(h,len(V));T=h,V
 assert T
 return orient(T,K)
def save(file,shape,R,data):
 path=Path(file);tmp=path.with_name(path.name+'.tmp-'+str(os.getpid()));h=hashlib.sha256()
 with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0,compresslevel=1)as g:
  w=(f'FMMQ1 {shape[0]} {shape[1]} {shape[2]} {R}\n').encode();h.update(w);g.write(w)
  for W,U in data:
    s=encode(W,U);h.update(s);g.write(s)
 tmp.replace(path)
 return h.hexdigest()
def run(K):
 J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text());W=next(z for z in J['winners']if z['shape']==list(K))
 X=CAT[W['source_id']]['source'];P=W['partitions'];assert tuple(map(sum,P))==K
 inv=[];budget=0
 for h,v,r in W['leaf_histogram']:
   shape,A=leaf(tuple(h));rank=len(A);budget+=v*rank;name='x'.join(map(str,shape))+f'_m{rank}_Q_D43-leaf.txt.gz'
   s=save(CACHE/name,shape,rank,A)
   inv.append(dict(shape=h,estimated=r,exact_material_leaf_rank=rank,leaf_count=v,file=name,sha256_uncompressed=s))
 R,T=outer_mats(X['file'],tuple(W['permutation']),W['axis_gauges'])
 t=time.perf_counter();basename='x'.join(map(str,K))+f'_m{budget}_Q_D43-multilevel-dyadic-gauge';part=Path(basename+'.partial.gz');N=0;C=Counter();H={}
 with gzip.GzipFile(filename=str(part),mode='wb',mtime=0,compresslevel=1)as g:
  for s,h,r,w,V in composed(R,T,P,leaf):
   C[tuple(sorted(h))]+=1
   if s not in H:print(s,h,r,N,time.perf_counter()-t,flush=True)
   N+=1;H[s]=H.get(s,0)+1;g.write(encode(w,V))
 assert N==budget
 assert C=={tuple(z['shape']):z['exact_material_leaf_rank']*z['leaf_count']for z in inv}
 dest=Path(basename+'.txt.gz');h0=f'FMMQ1 {K[0]} {K[1]} {K[2]} {N}\n'.encode();sha=hashlib.sha256(h0)
 with dest.open('wb')as f:
    with gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=1)as g:g.write(h0)
    with part.open('rb')as z:shutil.copyfileobj(z,f)
 with gzip.open(part,'rb')as f:
    while (line:=f.read(1<<20)):sha.update(line)
 part.unlink()
 A0=dict(shape=K,rank=N,old=W['old'],artifact=dest.name,sha256_uncompressed=sha.hexdigest(),outer_rows=prod(R)**2,outer=X,outer_permutation=W['permutation'],partitions=P,gauges=W['axis_gauges'],leaf_inventory=inv,term_counts=H)
 Path(basename+'-certificate.json').write_text(json.dumps(A0,indent=2)+'\n');print({k:v for k,v in A0.items()if k not in ('term_counts','leaf_inventory')},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))))
