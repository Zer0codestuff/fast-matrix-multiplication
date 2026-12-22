"""Exact 6x6x7 -> 6x6x6 codim1 projective restriction census.
Also try exact paired-span recompression on bounded top distinct maps."""
from pathlib import Path
import bz2,re,ast,collections as co,itertools as it,math,hashlib,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1956_four_anchor_independent_replay import rows,null,dot
from fmm_a1978_D1041_8_to_6_coordinate_frontier import brent
def verify(F,ds):
 m,n,p=ds;d=(m*n,n*p,m*p);T=[0]*(d[0]*d[1]*d[2])
 for U,V,W in F:
  A,B,C=[[(j,z)for j,z in enumerate(v)if z]for v in(U,V,W)]
  for (i,u),(j,v)in it.product(A,B):
   for k,w in C:T[(i*d[1]+j)*d[2]+k]+=u*v*w
 return sum(T[(a*d[1]+b)*d[2]+w]!=int(a%n==b//p and w==a//n*p+b%p)for a,b,w in it.product(*(range(s)for s in d)))
def transpose(A,r,c):
 return [A[i*c+j]for j,i in it.product(range(c),range(r))]
def data(fname,ds):
 raw=Path(fname).read_bytes();s=bz2.decompress(raw).decode('utf-8')
 X=[]
 for d in re.finditer(r'Matrix\((\d+),\s*(\d+),\s*(\[\[[-\d,\[\] ]+\]\])\)',s):
  n,m=map(int,d.groups()[:2]);A=ast.literal_eval(d.group(3))
  assert len(A)==n and all(len(r)==m and all(type(z)is int for z in r)for r in A)
  X.append(A)
 assert len(X)==3;X[2]=list(map(list,zip(*X[2])))
 m,n,p=ds;D=(m,n,p);O=[]
 for f in it.product((0,1),repeat=3):
  F=[[transpose(X[h][i],D[(h+1)%3] if h<2 else p,D[h] if h<2 else m) if f[h]else X[h][i]for h in range(3)]for i in range(len(X[0]))]
  if verify(F,ds)==0:O.append((F,f))
 assert len(O)==1
 return *O[0],hashlib.sha256(raw).hexdigest()
def ray(A):
 D=M(A);R,k=D.rref()
 return tuple(R[0,j]for j in range(R.ncols()))if k==1 else None
def flattened(A):return [z for r in rows(A)for z in r]
def reduced(F,u,v):
 E=M(null([list(v)],7)).transpose();C=rows(E);P=M([r+[z]for r,z in zip(C,u)]);L=M(rows(P.inv())[:6])
 assert L*E==M([[int(i==j)for i in range(6)]for j in range(6)])
 out=[]
 for U,V,W in F:
  X=M([V[i:i+7]for i in range(0,42,7)])*L.transpose();Y=M([W[i:i+7]for i in range(0,42,7)])*E
  if X.rank()and Y.rank():out.append([list(map(Q,U)),flattened(X),flattened(Y)])
 return out
def compress(F,h):
 a,b=(h+1)%3,(h+2)%3
 W=[[x*y for x in t[a]for y in t[b]]for t in F]
 # Concise support reduction with exact output relations, not scalar picks.
 U=M(W).transpose();P,s=U.rref()
 idx=[next(j for j in range(len(F))if P[i,j])for i in range(s)]
 if s==len(F):return F
 C=M([[F[q][h][i]for i in range(36)]for q in range(len(F))])
 R=M(rows(P)[:s])*C;assert M(list(zip(*(W[q]for q in idx))))*R==U*C
 X=[]
 for j,q in enumerate(idx):
  A=[f.copy()for f in F[q]];A[h]=rows(R)[j]
  if any(A[h]):X.append(A)
 return X
def main():
 P='FMM-A1984-Lille-KauersWood-667-183-LRP.bz2'
 F,orientation,digest=data(P,(6,6,7));B,C=co.defaultdict(set),co.defaultdict(set)
 for i,(_,v,w)in enumerate(F):
  for g,T in ((B,v),(C,w)):
   l=ray([T[j:j+7]for j in range(0,42,7)])
   if l:g[l].add(i)
 S=set(B)|set(C);z=next(tuple(Q(t)**i for i in range(7))for t in range(2,100)if tuple(Q(t)**i for i in range(7))not in S and all(dot(v,[Q(t)**i for i in range(7)])for v in S))
 U=sorted([(len(F)-len(B[u]|C[v]),u,v)for u,v in it.product([*B,z],[*C,z])if dot(u,v)],key=lambda x:x[0])
 print('rays',len(B),len(C),'feasible',len(U),'minimum raw',U[0][0],'histogram',sorted(co.Counter(x[0]for x in U).items()),flush=True)
 O=[];best=999
 for raw,u,v in U[:32]:
  G=reduced(F,u,v);assert len(G)==raw
  C0=[compress(G,h)for h in range(3)];p=min(map(len,C0))
  O.append(dict(raw=raw,paired=[len(w)for w in C0],u=list(map(str,u)),v=list(map(str,v))))
  if p<best:
   best=p;T=min(C0,key=len)
   den=math.lcm(*(int(z.denominator)for F0 in T for z in F0[0])) if False else 1
   assert verify(T,(6,6,6))==0
   data0=dict(n=best,raw=raw,checked=6**6,u=list(map(str,u)),v=list(map(str,v)),terms=[[[str(z)for z in w]for w in f]for f in T])
   print('best',best,'raw',raw,flush=True)
 with open('FMM-A1984-KauersWood-667-exact-hyperplane-result.json','x')as file:
  json.dump(dict(source_digest=digest,orientation=orientation,num_input_rays=len(B),num_output_rays=len(C),pair_count=len(U),
                 literal_min=U[0][0],scanned=O,best=data0),file,indent=2)
if __name__=='__main__':main()
