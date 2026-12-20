"""Look for new literal small-pencil geometry after exact integral/finite-field seed changes."""
import json,itertools,collections,argparse,hashlib,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-seeds',type=int,default=60);a=p.parse_args()
F=json.load(open('FMM-A773-recent-verified-seed-pair-span-rank.json'));D=[49,63,63]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def rref(V):
 B=basis(V);C=[]
 for i,x in sorted(B.items()):
  for j,u in C:
   if x>>j&1:x^=u
  C.append((i,x))
 return C
def rank(V):return len(basis(V))
def compact(V):
 B={};R=[]
 for v in V:
  t=0
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=(v,1<<len(B));t^=1<<(len(B)-1);break
   p,w=B[i];v^=p;t^=w
  R.append(t)
 return len(B),R
def rem(x,B):
 for i,v in sorted(B.items(),reverse=True):
  if x>>i&1:x^=v
 return x
def read(f):
 W=json.load(open(f))
 if all(k in W for k in 'uvw'):return list(zip(*(list(map(bt,W[k]))for k in 'uvw')))
 return list(map(tuple,W['scheme']))
def vr(T):
 W=set()
 for p in T:W.symmetric_difference_update(itertools.product(*[list(bits(w))for w in p]))
 return W=={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
def pair(u,v,e):return sum(v<<(i*e)for i in bits(u))
def factor(x,u,v):
 rows=[(x>>(i*v))&((1<<v)-1)for i in range(u)];B=list(basis(rows).values())
 if not B:return []
 if len(B)==1:return [(mask(i for i,y in enumerate(rows)if y),B[0])]
 if len(B)>2:return None
 u,v=B;w=u^v;return [(mask(j for j,z in enumerate(rows)if z in (u,w)),u),
  (mask(j for j,z in enumerate(rows)if z in (v,w)),v)]
def intrinsic(S,a):
 N,T=zip(*[compact(L)for L in zip(*S)]);F=list(zip(*T));flat=[]
 for k in range(3):
  b,c=[j for j in range(3)if j!=k]
  A=[xsum(pair(y[b],y[c],N[c])for y in F if y[k]>>j&1)for j in range(N[k])]
  flat.append(rank(A))
 if max(flat)>=4:return None,flat
 b,c=[j for j in range(3)if j!=a]
 Q=[xsum(pair(y[b],y[c],N[c])for y in F if y[a]>>j&1)for j in range(N[a])]
 assert len(Q)==2
 A=[pair(u,v,N[c])for u,v in itertools.product(range(1,1<<N[b]),range(1,1<<N[c]))]
 for P in itertools.combinations(A,3):
  B=basis(P)
  if not any(rem(x,B)for x in Q):return P,flat
 return None,flat
out=[];start=time.monotonic();known=set()
for K in F['seeds'][:a.max_seeds]:
 if time.monotonic()-start>a.seconds:break
 f=K['path'];T=read(f);assert len(T)==313
 res=[]
 for a0 in range(3):
  b,c=[j for j in range(3)if j!=a0]
  aff=hashlib.sha256(str(rref(pair(v[b],v[c],D[c])for v in T)).encode()).hexdigest()
  G=collections.defaultdict(list);Z=[v[a0]for v in T]
  for i,v in enumerate(Z):G[v].append(i)
  H=set()
  for u,v,w in set(tuple(sorted((u,v,u^v)))for u,v in itertools.combinations(G,2)):
   I=sorted(G.get(u,[])+G.get(v,[])+G.get(w,[]))
   H.update(h for h in itertools.combinations(I,4)if len(set(Z[i]for i in h))>=2)
  near=[];hard=[];X0={i:pair(v[b],v[c],D[c])for i,v in enumerate(T)}
  for t in sorted(H):
   U=sorted(set(Z[h]for h in t));A0=[0,U[0],U[1],U[0]^U[1]];p=[A0.index(Z[i])for i in t]
   R0=[]
   for aa in [1,2,3]:
    X=xsum(X0[i]for i,g in zip(t,p)if (g&aa).bit_count()%2)
    R0.append(len(basis([(X>>(j*D[c]))&((1<<D[c])-1)for j in range(D[b])])))
   if sum(R0)<=6:
    near.append(dict(helpers=t,scalar_ranks=R0))
    V,flat=intrinsic([T[i]for i in t],a0)
    if V:hard.append(dict(helpers=t,compact_dyads=V,flatten=flat))
  res.append(dict(axis=a0,pair_span_sha=aff,new_span=aff not in known,pencils=len(H),near=near,intrinsic_hits=hard))
  known.add(aff)
 out.append(dict(seed=f,axes=res))
 if any(x['intrinsic_hits']for x in res):print('intrinsic candidate',f,[(x['axis'],x['intrinsic_hits'])for x in res if x['intrinsic_hits']],flush=True);break
print('seeds',len(out),'distinct paired spans',len(known),'near tetrads',sum(len(q['near'])for x in out for q in x['axes']),
 'intrinsic hits',sum(len(q['intrinsic_hits'])for x in out for q in x['axes']),flush=True)
with open('FMM-A780-alternate-seed-intrinsic-pencils.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
