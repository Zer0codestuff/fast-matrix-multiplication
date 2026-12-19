"""Generate exact projected rank-7 gauge stencils for eight local strata cells."""
from collections import defaultdict
from itertools import product,permutations
from functools import lru_cache as memo
from pathlib import Path
from math import gcd
import json,time,sys
D=Path(__file__).resolve().parent
E=D.parent/'astra-E';sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read
A=list(product(range(2),repeat=3))
P=[(1,0),(0,1),(1,1),(1,-1)]
G=[(a,b,c,d)for (a,c),(b,d)in permutations(P,2)]
def mm(U,V):
 a,b,c,d=U;p,q,r,s=V
 return (a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s)
def adj(U):
 a,b,c,d=U;return d,-b,-c,a
def det(U):
 a,b,c,d=U;return a*d-b*c
def norm(V):
 h=gcd(*V)
 if not h:return 0,V
 if next(x for x in V if x)<0:h=-h
 return h,tuple(a//h for a in V)
def mask(P,F):
 M=tuple(sum(1<<l for l in {a[j]*2+a[(j+1)%3]for k,a in enumerate(A)if F&(1<<k)})for j in range(3))
 H=sum(1<<k for k,a in enumerate(A)if all(M[j]&(1<<(a[j]*2+a[(j+1)%3]))for j in range(3)))
 assert H==F
 return M
def cropped(R,M):
 L=[]
 for U in R:
  z=1;N=[]
  for u,m in zip(U,M,strict=True):
   a,v=norm(tuple(x if m&(1<<j)else 0 for j,x in enumerate(u)))
   if not a:break
   z*=a;N.append(v)
  if len(N)==3:L.append((z,tuple(N)))
 return tuple(sorted(L))
def merge(T,j):
 D={};j1,j2=[k for k in range(3)if k!=j]
 for w,U in T:
  k=U[j1],U[j2];V=D.setdefault(k,[0]*4)
  for i,t in enumerate(U[j]):V[i]+=w*t
 N=[]
 for k,v in D.items():
  g,V=norm(v)
  if not g:continue
  U=[None]*3;U[j]=V;U[j1],U[j2]=k;N.append((g,tuple(U)))
 return tuple(sorted(N))
def mergefamily(T):
 # Only seven original terms, and each true merge decreases cardinality.
 pool={T};todo=[T]
 for S in todo:
  for j in range(3):
   U=merge(S,j)
   if len(U)<len(S)and U not in pool:pool.add(U);todo.append(U)
 return todo
@memo(None)
def shape(U):
 h=0
 for j in range(3):
  if any(U[j][:2])and (U[(j-1)%3][0] or U[(j-1)%3][2]):h|=1<<j
 return h
def profile(T):
 N=[0]*8
 for w,U in T:N[shape(U)]+=1
 return tuple(N)
def check(T,F,D):
 C=defaultdict(int)
 for w,U in T:
  for a,b,c in product(*[[(q,z)for q,z in enumerate(x)if z]for x in U]):
   C[a[0],b[0],c[0]]+=w*a[1]*b[1]*c[1]
 assert {k:v for k,v in C.items()if v}=={(i*2+j,j*2+k,k*2+i):D for m,(i,j,k)in enumerate(A)if F&(1<<m)}
def run():
 FS=[f for f in range(1,256)if all(not(f>>j&1)or all(not(j&k==k)or f>>k&1 for k in range(8))for j in range(8))]
 # 19 ideals are pairwise-supported in three binary axes except one 7-cell ideal.
 FS=[f for f in FS if sum(1<<k for k,a in enumerate(A)if all(any(f>>i&1 and b[j]==a[j]and b[(j+1)%3]==a[(j+1)%3]for i,b in enumerate(A))for j in range(3)))==f]
 H=[mask(None,f)for f in FS];W=[{}for f in FS];t=time.perf_counter()
 J=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())
 Z={z.get('file'):z for z in json.load(open(D.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 for S in J:
  q=S['source'];i=S['source_id']
  if q['shape']!=[2,2,2]:continue
  T=[tuple(tuple(int(z)for z in U0)for U0 in U)for U in read([2,2,2],Z[q['file']])]
  assert all(len(U)==3 for U in T);check(tuple((1,U)for U in T),255,1)
  for GG in product(G,repeat=3):
   I=[adj(g)for g in GG];k=det(GG[0])*det(GG[1])*det(GG[2])
   R=[tuple(mm(mm(I[j],U[j]),GG[(j+1)%3])for j in range(3))for U in T]
   for f,M,V in zip(FS,H,W,strict=True):
     U=cropped(R,M)
     for U0 in mergefamily(U):
      p=profile(U0)
      if p not in V:
       check(U0,f,k);V[p]=dict(profile=p,source=q,source_id=i,gauges=GG,denominator=k,products=U0)
  print(i,[len(V)for V in W],time.perf_counter()-t,flush=True)
 O=[dict(mask=f,boxes=M,stencils=list(V.values())) for f,M,V in zip(FS,H,W,strict=True)]
 Path('audit_D40_masked_strassen_stencils_result.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
 print('masks',FS,'profiles',sum(len(V)for V in W),flush=True)
if __name__=='__main__':run()
