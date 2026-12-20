"""Look for exact global dyad merges/common-factor compression beyond the F145 grouping."""
from collections import defaultdict,Counter
from itertools import product,combinations
from random import Random
from functools import lru_cache
from fractions import Fraction as F
from flint import fmpq,fmpq_mat
from F40_cross_group_rank_substitution import cols,rows,ys,rankfactor
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys,gzip,hashlib
P=(1<<61)-1
def mod(w):
   return int(w.numerator)%P*pow(int(w.denominator),-1,P)%P
class Port:
 def __init__(self,J,leg):
    self.J=J;self.n=J['n'];self.T=J['terms'];R=Random(330+leg)
    V=[(0,0)]+[(R.randrange(1,P),R.randrange(1,P))for _ in range(self.n)]
    def f(i):return V[i]if i>=0 else tuple(-w%P for w in V[-i])
    for k,i,j in J['gates']:
       A=f(i)
       if k=='a':V.append(tuple((a+b)%P for a,b in zip(A,f(j),strict=True)))
       else:w=mod(fmpq(j));V.append(tuple(a*w%P for a in A))
    self.K=[]
    for i in self.T:
       a,b=f(i)
       if a:self.K.append((1,b*pow(a,-1,P)%P))
       elif b:self.K.append((0,1))
       else:self.K.append((0,0))
 @lru_cache(maxsize=24000)
 def vector(self,i):
    if i<0:return {j:-w for j,w in self.vector(-i).items()}
    if not i:return {}
    if i<=self.n:return {i-1:fmpq(1)}
    k,a,b=self.J['gates'][i-self.n-1];V=self.vector(a)
    if k=='s':
       w=fmpq(b);return {j:v*w for j,v in V.items()if v*w}
    Z=V.copy()
    for j,w in self.vector(b).items():
       w+=Z.get(j,0)
       if w:Z[j]=w
       else:Z.pop(j,None)
    return Z
 def at(self,t):return self.vector(self.T[t])
 def normalize(self,t):
    v=self.at(t);a=v[min(v)];return tuple(sorted((i,x/a)for i,x in v.items())),a
def rmod(T):
    L={}
    for U in T:
       W={i:mod(w)for i,w in U.items()if w};W={i:w for i,w in W.items()if w}
       while W:
          j=min(W);w=W[j];A=L.get(j)
          if A is None:
             v=pow(w,-1,P);L[j]={i:x*v%P for i,x in W.items()};break
          for i,x in A.items():
             v=(W.get(i,0)-w*x)%P
             if v:W[i]=v
             else:W.pop(i,None)
    return len(L)
def run(src,stock):
    t0=time.perf_counter();e=f'{src}-F145-GLOBAL-SIGNED-DAG-stock{stock}';cert=json.loads((p/(e+'.json')).read_text());q=tuple(cert['shape']);assert cert.get('post_scale')is None
    ff=gzip.open(p/cert['dag'],'rb').read();assert hashlib.sha256(ff).hexdigest()==cert['raw_sha'];T=json.loads(ff)
    A=[Port(J,i)for i,J in enumerate(T)];n=len(A[0].K);r0=Counter();rel=[];savings=[]
    for j in range(3):
       ll=[i for i in range(3)if i!=j];X=defaultdict(list)
       for i,h in enumerate(A[j].K):X[h].append(i)
       S=Counter();match=[]
       for Z in X.values():
          if len(Z)<2:continue
          Q=defaultdict(list)
          for i in Z:
             h,w=A[j].normalize(i);Q[h].append((i,w))
          for h,Z0 in Q.items():
             m=len(Z0);S[m]+=1
             if m<2:continue
             X0=[A[ll[0]].at(i)for i,w in Z0];Y0=[A[ll[1]].at(i)for i,w in Z0]
             x,y=rmod(X0),rmod(Y0);r0['nontrivial groups']+=1
             if x==y==m:continue
             u=sorted({i for U in X0 for i in U});v=sorted({i for U in Y0 for i in U})
             B=fmpq_mat([[z.get(i,0)for z in X0]for i in u]);C=fmpq_mat([[w*z.get(i,0)for i in v]for z,(_,w) in zip(Y0,Z0,strict=True)])
             # Smaller exact cores on each side avoid making a huge matrix.
             B0,B1=rankfactor(B);C0,C1=rankfactor(C);k=(B1*C0).rank()
             if k>=m:continue
             X1,Y1=rankfactor(B1*C0);F0=B0*X1;G0=Y1*C1;assert len(Z0)>k
             match.append((m,k,[i for i,w in Z0]))
             L=[]
             for i in range(k):
                D=[None]*3;D[j]=h;D[ll[0]]=tuple((a,F0[t,i])for t,a in enumerate(u)if F0[t,i]);D[ll[1]]=tuple((a,G0[i,t])for t,a in enumerate(v)if G0[i,t]);L.append(tuple(D))
             savings.append((m-k,j,tuple(i for i,w in Z0),L))
       print('mode',j,'hist',S,'candidates',match,time.perf_counter()-t0,flush=True)
       rel.append(dict(mode=j,histogram=S,strict_exact_groups=match))
       Port.vector.cache_clear()
    O=dict(shape=q,base=n,wins=len(savings),modes=rel,counts=r0,seconds=time.perf_counter()-t0,
      scope='Projective fingerprint buckets are only a search index; exact projective A/B/C coincidences and exact low-dimensional Q factorizations for all deficient modular groups. No arbitrary overlapping/local tensor-rank claim.')
    if savings:
       done=set();L=[]
       for g,j,S,W in sorted(savings,key=lambda R:-R[0]):
          if done.intersection(S):continue
          done.update(S);L.extend(W)
       n0=n-len(done)+len(L)
       from compose_E20_exact_rectangular import pack
       def gen():
          for i in range(n):
             if i not in done:yield F(1),[dict((j,F(str(w)))for j,w in V.at(i).items())for V in A]
          for U in L:yield F(1),[dict((j,F(str(w)))for j,w in V)for V in U]
       Q,Z=pack(q,gen());assert len(Z)==n0
       f=p/f'12x96x82_m{n0}_Q_F330-gate-factor-recompression.txt.gz';h=put(f,Q,n0,iter(Z));O.update(new=n0,file=f.name,raw_sha=h,exact_disjoint_groups=len(savings))
    (p/f'F330-{src}-GLOBAL-COMMON-FACTOR-RECOMPRESSION-stock{stock}.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
