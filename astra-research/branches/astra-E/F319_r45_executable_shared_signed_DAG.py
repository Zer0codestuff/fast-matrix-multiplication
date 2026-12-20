"""Compile the entire F145 hierarchy to one signed-alias DAG per physical mode."""
from collections import Counter
from itertools import product,accumulate,permutations
from fractions import Fraction as F
import json,time,sys,gzip,hashlib,os
from F272_weighted_stock_best_adjoint import run_row
from F312_F145_compiled_full_leaf_portfolio import dual,tx
from F169_r45_nested_arithmetic_ledger import grouped_stage
from F219_replay_entire_rank63_arithmetic_circuit import apply
from F266_laderman23_matched_compiler_and_nested import adjoint
from F175_r45_independent_receiver_atlas import p

class Machine:
 def __init__(self,n,mode):
    self.n=n;self.mode=mode;self.N=[None]*(n+1);self.cache={};self.stats=Counter();self.stage='roots'
 def roots(self):return [Atom(self,i)for i in range(1,self.n+1)]
 def node(self,key):
    ix=self.cache.get(key)
    if ix is None:
       ix=len(self.N);self.cache[key]=ix;self.N.append(key);self.stats[self.stage,key[0]]+=1
    return ix
 def add(self,a,b):
    if not a:return b
    if not b:return a
    if a==-b:return 0
    if abs(a)>abs(b):a,b=b,a
    s=1 if a>0 else -1
    return s*self.node(('a',a*s,b*s))
 def mul(self,a,w):
    if not w or not a:return 0
    if w<0:return -self.mul(a,-w)
    if w==1:return a
    if w==2:return self.add(a,a)
    s=1 if a>0 else -1
    return s*self.node(('s',a*s,F(w)))
 def output(self,Y):
    V=tuple(x.i for x in Y);keep=set();todo=[abs(i)for i in V if i]
    while todo:
       i=todo.pop()
       if i in keep:continue
       keep.add(i)
       if i<=self.n:continue
       k,a,b=self.N[i];todo.append(abs(a))
       if k=='a':todo.append(abs(b))
    assert all(i in keep for i in range(1,self.n+1)),('input-not-used',self.mode)
    G=[];R={i:i for i in range(self.n+1)}
    def ren(x):return (-1 if x<0 else 1)*R[abs(x)]
    for i in sorted(keep):
       if i<=self.n:continue
       k,a,b=self.N[i];R[i]=len(R);G.append([k,ren(a),ren(b)if k=='a'else str(b)])
    return dict(mode=self.mode,n=self.n,terms=[ren(i)for i in V],gates=G,adds=sum(k=='a'for k,a,b in G),scales=sum(k=='s'for k,a,b in G),
      zeros=sum(not i for i in V),raw_stages=[(k,v)for k,v in sorted(self.stats.items())],unpruned=len(self.N)-self.n-1)
class Atom:
 __slots__=('G','i')
 def __init__(self,G,i):self.G=G;self.i=i
 def __mul__(self,w):return Atom(self.G,self.G.mul(self.i,w))
 __rmul__=__mul__
 def __add__(self,Y):
    if isinstance(Y,Atom):
       assert self.G is Y.G
       return Atom(self.G,self.G.add(self.i,Y.i))
    assert Y==0;return self
 __radd__=__add__

def tape_parts(name):return json.loads((p/name).read_text())
def outer(name):
   it=iter((p/name).read_text().split());lo,hi,n=map(int,[next(it)for _ in range(3)])
   W=[[int(next(it))for t in range(int(next(it)))]for _ in range(3)];D=list(map(sum,W));H=[list(accumulate((0,*x)))for x in W];E=list(map(len,W))
   for gi in range(n):
    f=next(it);K=tuple(int(next(it))for _ in range(3));rank,m,r=map(int,[next(it)for _ in range(3)]);assert K[2]==m*lo+r*hi;G=[]
    for a in range(1+2*(m+r)):
      j=0 if a==0 else 1+(a-1)%2;k=(j+1)%3;G.append(tuple(int(next(it))for _ in range(E[j]*E[k])))
    L=[]
    for j in range(3):
      k=(j+1)%3;M=[]
      for x,y in product(range(K[j]),range(K[k])):
         a=0
         if j:
            z=y if j==1 else x
            if z<m*lo:a=1+2*(z//lo)+(j==2);w=z%lo
            else:a=1+2*m+2*((z-m*lo)%r)+(j==2);w=lo+(z-m*lo)//r
            if j==1:y=w
            else:x=w
         V=tuple(((H[j][i]+x)*D[k]+H[k][l]+y,v)for (i,l),v in zip(product(range(E[j]),range(E[k])),G[a],strict=True)if v and x<W[j][i] and y<W[k][l])
         M.append(V)
      L.append(M)
    yield tuple(D),K,rank,L
   assert next(it,None) is None

def evalrows(S,X,G):
   V=[]
   for U in S:
      if U:V.append(sum(w*X[i]for i,w in sorted(U)))
      else:V.append(Atom(G,0))
   return V

def kron(G,Q,P,T,U,j,X,side):
   k=(j+1)%3;n,m=Q[j],Q[k];r,s=P[j],P[k];Z=[[X[(i*r+a)*(m*s)+l*s+b]for a,b in product(range(r),range(s))]for i,l in product(range(n),range(m))]
   w,v=len(Z),len(Z[0]);assert (w,v)==(T['input'],U['input'])
   if side==0:
      R=[run_row(T,[Z[i][a]for i in range(w)])for a in range(v)]
      R=[run_row(U,list(x))for x in zip(*R,strict=True)]
   else:
      R=[run_row(U,x)for x in Z]
      R=list(zip(*(run_row(T,list(x))for x in zip(*R,strict=True)),strict=True))
   return [y for x in R for y in x]
def forward(T):return [T[0],T[1],dual(T[2])]
def simple(t,X):
   return adjoint(t,X)if t['transposed']else apply(t,X)
def grouped(T,U,G,D,K,E,j,X):
   # (6,12,24) underlying source, requested orientation (6,24,12).
   I=next(z for z in permutations(range(3))if tuple(D[i]for i in z)==K)
   a,b=I[j],I[(j+1)%3];flip=(a+1)%3!=b;o=b if flip else a
   if flip:X=tx(X,K[j],K[(j+1)%3])
   Y=[]
   for H,f,L in E:
      u=evalrows(L[o],X,G)
      Y.extend(run_row(T[o],u)if H[-1]==6 else simple(U[o],u))
   return Y
def run(cap,finalise=None):
   t0=time.perf_counter();a=tape_parts('F305-SMIRNOV40-WEIGHTED-COMPILED-3000.json')['records'][0]
   L=tape_parts('F266-LADERMAN23-EXACT-ADJOINT-AND-NESTED.json')['original']['tape']
   L=[*L[:2],dict(L[2],transposed=not L[2]['transposed'],direction_verified_adds=L[2]['direction_verified_adds']+L[2]['source_outputs']-L[2]['source_inputs'] if L[2]['transposed'] else L[2]['verified_adds']+L[2]['source_outputs']-L[2]['source_inputs'])]
   # For reverse->direct, reset to the original direct certificate count.
   if not L[2]['transposed']:L[2]['direction_verified_adds']=L[2]['verified_adds']
   a=forward(a['tapes'])
   base=tape_parts('F300-ORLY74-MATCHED-COMPILED-3000.json')['records']
   if cap>=2:
      base+=tape_parts('F317-ORLY74-NATIVE-EXACT-TAPES-3000.json')['records']
   b=base[cap];b0=forward(b['tapes'])
   r950_file=os.environ.get('FMM_R950_COMPILER','F309-R950-BLOCK-FACTOR-TWO-STAGE-CSE-cap0-layouts4.json');C=tape_parts(r950_file)['directions'];assert all(not r['chosen'].get('virtual_scale')for r in C);C=[r['chosen']['tapes']for r in C]
   D,E=grouped_stage('known/section8/2x4x8-r51-perminov_ZT-4f864e0.json',{(3,3,6):'Smirnov40',(3,3,3):'Laderman23'})
   stage=next(u for u in tape_parts('F312-F145-EXACT-NESTED-ARITHMETIC-FULL.json')['leaf_2960']if u['stock']==base[1]['file'])
   orders=[0 if u['best']['order']=='outer-first'else 1 for u in stage['legs']]
   H=list(outer('F145-12x96x82-inputs.txt'));Q=H[0][0];R=[];ledger=Counter();pending=[]
   for leg in range(3):
     G=Machine(Q[leg]*Q[(leg+1)%3],leg);root=G.roots();Y=[]
     for sub_no,(_,K,n,M)in enumerate(H):
       G.stage='outer';V=evalrows(M[leg],root,G);G.stage=str(n)
       if n==1029:Z=grouped(a,L,G,D,K,E,leg,V)
       elif n==950:
          Z=V
          for T in C[leg]:Z=run_row(T,Z)
       elif n==2960:Z=kron(G,(3,3,6),(2,8,6),a[leg],b0[leg],leg,V,orders[leg]^(leg==2))
       else:raise ValueError(n)
       assert len(Z)==n;Y.extend(Z)
     assert len(Y)==44753
     pending.append((G,Y))
   post=None
   if finalise is not None:pending,post=finalise(pending);ledger.update(scales=(Q[0]*Q[2] if post not in ('1','-1','2','-2')else 0),adds=(Q[0]*Q[2] if post in ('2','-2')else 0))
   for leg,(G,Y)in enumerate(pending):
     B=G.output(Y);R.append(B);print('leg',leg,{k:v for k,v in B.items()if k not in ('terms','gates','raw_stages')},time.perf_counter()-t0,flush=True)
     ledger.update(adds=B['adds']+(44753-G.n if leg==2 else 0),scales=B['scales'])
   prefix=os.environ.get('FMM_DAG_PREFIX','F319');F0=p/f'{prefix}-F145-GLOBAL-SIGNED-DAG-stock{cap}.json.gz';S=json.dumps(R,separators=(',',':')).encode();h0=hashlib.sha256(S).hexdigest()
   with gzip.GzipFile(filename=F0,mode='wb',mtime=0,compresslevel=2)as H0:H0.write(S)
   rec=dict(shape=Q,products=44753,ledger=ledger,orly74=b['file'],stock_cap=cap,r950_tapes=r950_file,post_scale=post,per_leg=[{k:v for k,v in B.items()if k not in ('gates','terms')}for B in R],dag=F0.name,raw_sha=h0,seconds=time.perf_counter()-t0,
      scope='Exact compositional execution of previously verified weighted tapes and blocked stencil under rational signed-alias hash-consing. Includes precise final C transposition add correction. Not a flattened hardware measurement.')
   (p/f'{prefix}-F145-GLOBAL-SIGNED-DAG-stock{cap}.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
