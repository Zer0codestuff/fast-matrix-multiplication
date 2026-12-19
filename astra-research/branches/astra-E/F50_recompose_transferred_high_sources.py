"""Re-use the cross-group compressed high tensor as a standalone outer source; compare pinned catalog optimally over balanced block positions."""
from pathlib import Path
from itertools import product,permutations,combinations
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys,time
from F33_p7_pencil_atlas import source
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent;D=p.parent/'astra-D'
def atoms(Z,q):
 return [tuple(tuple((i//q[(j+1)%3],i%q[(j+1)%3],F(str(x)))for i,x in enumerate(V.entries())if x)for j,V in enumerate(S))for S in Z]
def check(q,T):
 D=defaultdict(F)
 for Z in T:
  for ((a,b,x),(i,j,y),(l,n,z))in product(*Z):D[a,b,i,j,l,n]+=x*y*z
 assert {k:x for k,x in D.items()if x}=={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,q))}

def cases(T,q,info):
 P=[]
 for x in permutations(range(3)):
  y=tuple(q[i]for i in x);Z=[]
  for U in T:
   Z.append(tuple(U[i]if (i+1)%3==j else tuple(sorted((b,a,v)for a,b,v in U[j]))for i,j in zip(x,x[1:]+x[:1],strict=True)))
  masks=[];res=[]
  for u in Z:
   masks.append(tuple((sum(1<<x for x in {a for a,b,c in u[j]}),sum(1<<x for x in {b for a,b,c in u[(j+2)%3]}))for j in range(3)))
  for leg in range(3):
   G=defaultdict(list)
   for i,u in enumerate(Z):
    z=u[leg][0][2];G[tuple((a,b,c/z)for a,b,c in u[leg])].append(i)
   for g in G.values():
    for r in range(2,min(len(g),4)+1):res.extend((leg,h)for h in combinations(g,r))
    if len(g)>4:res.append((leg,tuple(g)))
  P.append((y,len(T),tuple(masks),tuple(res),dict(info,axis_permutation=x)))
 return P

def go(C,P):
 dim,f,N,groups,W,_=source();J=json.loads((p/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json').read_text());q=(2,4,5);H={};K={};t0=time.time();C0=[s for s in J['results']if s['changes']];
 for row in C0:
    Z=[]
    for h,((i,j),(L,R),r) in enumerate(zip(groups,row['factorization'],row['new_ranks'],strict=True)):
       w=W[i];A=tuple((a//4,a%4,F(str(c/w)))for a,c in enumerate(N[i][0].entries())if c)
       for t in range(r):
          B=tuple((a,b,F(L[a*5+b][t]))for a,b in product(range(4),range(5))if F(L[a*5+b][t]));C1=tuple((a,b,F(R[t][a*2+b]))for a,b in product(range(5),range(2))if F(R[t][a*2+b]));Z.append((A,B,C1))
    check(q,Z);
    for U in cases(Z,q,dict(kind='transfer',basis=row['basis'])):H.setdefault(U[:4],U[-1]);
 for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']:
    if sorted(z.get('format',[]))!=list(q) or not z.get('multiplications')or z.get('border')or z.get('commutative')or not set(z.get('fields',[]))&{'Q','Z','ZT'}:continue
    for y in set(permutations(z['format'])):
      T=outer_read(y,z);Z=[tuple(tuple((i//y[(j+1)%3],i%y[(j+1)%3],F(str(x)))for i,x in enumerate(V)if x)for j,V in enumerate(S))for S in T]
      try:assert all(all(V)for V in Z);check(y,Z)
      except AssertionError:continue
      break
    else:continue
    for U in cases(Z,y,dict(kind='catalog',file=z.get('file'),source=z.get('source'))):K.setdefault(U[:4],U[-1]);
 print('sources',len(C0),len(H),len(K),'sec',time.time()-t0,flush=True)
 record=[]
 for c in C:
  for V in (K,H):
   best=P[tuple(sorted(c))];win=None;count=0
   for (R,n,M,G),sid in V.items():
     for width in product(*(combinations(range(o),k%o)for k,o in zip(c,R,strict=True))):
        u=tuple(sum(1<<j for j in v)for v in width);B0=tuple(k//o for k,o in zip(c,R,strict=True));E=[tuple(b+int(bool(a&u[j] and d&u[j]))for j,(b,(a,d))in enumerate(zip(B0,S)))for S in M];prices=[P[tuple(sorted(w))]for w in E];a0=sum(prices);vals=[];tot=0
        for leg,T in G:
           d=(leg+2)%3;Z=tuple(sum(E[i][j]for i in T)if j==d else max(E[i][j]for i in T)for j in range(3));
           if max(Z)>96:continue
           v=sum(prices[i]for i in T)-P[tuple(sorted(Z))]
           if v>0:vals.append((v,leg,T,Z));tot+=v
        if a0-tot>=best:continue
        take=[];B=set();w=a0
        for v,j,T,Z in sorted(vals,reverse=True):
           if B.isdisjoint(T):B.update(T);w-=v;take.append((j,T,Z,v));
        if w<best:best=w;win=dict(source=sid,outer_shape=R,outer_rank=n,wide=width,groups=take,unmerged=a0,rank=w)
        count+=1
   z=dict(shape=c,case='transfer'if V is H else 'catalog',rank=best,prior=P[tuple(sorted(c))],witness=win,count=count);record.append(z);print(z,flush=True)
 J=dict(source=f,scope='balanced block-width profiles, all position permutations, greedy group packing; no global or geometry exhaustive claim',sources=[len(K),len(H)],cases=record,sec=time.time()-t0);(p/'F50-TRANSFERRED-HIGH-AS-OUTER-TARGETS.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));go([tuple(map(int,z.split(',')))for z in sys.argv[1:]],P)
