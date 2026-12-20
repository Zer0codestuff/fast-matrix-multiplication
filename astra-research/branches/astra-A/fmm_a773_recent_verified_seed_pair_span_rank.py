"""Look for a true pair-column rank drop across recent locally verified FMM313 seeds."""
import json,itertools,collections,argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--per-branch',type=int,default=80);a=p.parse_args()
D=[49,63,63]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v,e):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def basis(V):
 B={};K=[];P=[]
 for j,w in enumerate(V):
  t=1<<j
  while w:
   k=w.bit_length()-1
   if k not in B:B[k]=(w,t);P.append(j);break
   u,c=B[k];w^=u;t^=c
  if not w:K.append(t)
 return B,K,P
def verify(S):
 W=set()
 for T in S:W.symmetric_difference_update(itertools.product(*[list(bits(w))for w in T]))
 return W=={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
def reduce_seed(T,ax):
 s,t=[i for i in range(3)if i!=ax];e=D[t]
 W=[pair(v[s],v[t],e)for v in T];B,K,P=basis(W)
 if not K:return len(B),None
 C={}
 for i,v in enumerate(T):
  x=W[i];h=0
  while x:
   k=x.bit_length()-1;y,c=B[k];x^=y;h^=c
  for j in bits(h):C[j]=C.get(j,0)^v[ax]
 L=[]
 for i in sorted(C):
  if not C[i]:continue
  t=list(T[i]);t[ax]=C[i];L.append(t)
 assert len(L)<=len(B)
 return len(B),L
out=[];seen=set();pos=[];ct=collections.Counter()
for b in 'ADEBF':
 path=Path(f'../astra-{b}')
 if not path.is_dir():continue
 C=[]
 for f in path.glob('*.json'):
  nm=f.name.lower();t=f.stat()
  if 26000<=t.st_size<=700000 and ('scheme' in nm or 'exact' in nm or 'paradigma'in nm or '313' in nm):C.append((t.st_mtime,str(f)))
 C.sort(reverse=True)
 for _,f in C[:a.per_branch]:
  try:
   W=json.load(open(f))
   if not isinstance(W,dict):continue
   if all(k in W for k in 'uvw')and int(W.get('m',0))==313 and all(len(W[k])==313 and len(W[k][0])==D[i]for i,k in enumerate('uvw')):
    T=list(zip(*(list(map(bt,W[k]))for k in 'uvw')))
   elif 'scheme'in W and isinstance(W['scheme'],list)and len(W['scheme'])==313 and all(isinstance(z,list) and len(z)==3 and all(isinstance(x,int)and 0<x<1<<D[i]for i,x in enumerate(z))for z in W['scheme']):
    T=[tuple(z)for z in W['scheme']]
   else:continue
   s=tuple(sorted(T))
   if s in seen:continue
   seen.add(s)
   R=[]
   for a0 in range(3):
    rank,S=reduce_seed(T,a0);R.append(rank)
    if S is not None and len(S)<=312 and verify(T)and verify(S):
     V=dict(n=[7,7,9],m=len(S))
     for i,k in enumerate('uvw'):V[k]=[[int(v0[i]>>j&1)for j in range(D[i])]for v0 in S]
     with open(f'FMM-A773-recent-seed-free{a0}-F2-exact{len(S)}-{len(pos)}.json','x')as file:json.dump(V,file,separators=(',',':'));file.write('\n')
     pos.append(dict(seed=f,axis=a0,rank=len(S)))
   out.append(dict(path=f,ranks=R));ct[b]+=1
  except (ValueError,TypeError,KeyError):continue
print('distinct recent seed candidates',len(out),dict(ct),'rank dropped',[(x['path'],x['ranks'])for x in out if min(x['ranks'])<313],
 'verified solutions',pos,flush=True)
with open('FMM-A773-recent-verified-seed-pair-span-rank.json','x')as file:json.dump(dict(seeds=out,solutions=pos),file,indent=2);file.write('\n')
