"""Find literal-coordinate separators for rank-two four-helper global pencils; extract small genuine residual."""
import collections,itertools,json,functools,argparse
p=argparse.ArgumentParser();p.add_argument('--field',choices=['F2','Q'],default='F2');a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def add(v,B):
 while v:
  i=v.bit_length()-1
  if i not in B:B[i]=v;return True
  v^=B[i]
 return False
def solve(B,R,ban):
 Ts=[]
 for k,A in enumerate(B):
  D=[]
  for j,vec in enumerate(A):
   if vec:D.append((j,vec,R[k][j]&~ban))
  Ts.append(D)
 r=[len(basis(k[1]for k in T))for T in Ts]
 if len(Ts[0])>len(Ts[1]):
  S=solve(B[::-1],R[::-1],ban)
  return None if S is None else S[::-1]
 U,V=Ts;U.sort(key=lambda t:(sum(bool(t[2]&w[2])for w in V),t[0]))
 n,m=r
 G=[mask(j for j,w in enumerate(V)if not(t[2]&w[2]))for t in U]
 @functools.lru_cache(maxsize=9000)
 def second(x):
  B={};P=[]
  for i in bits(x):
   if add(V[i][1],B):P.append(V[i][0])
  return P
 def rec(i,B,x,S):
  T=second(x)
  if len(T)<m:return None
  if len(S)==n:return [S,T]
  for j in range(i,len(U)-n+len(S)+1):
   C=B.copy()
   if not add(U[j][1],C):continue
   R=rec(j+1,C,x&G[j],S+[U[j][0]])
   if R:return R
  return None
 return rec(0,{},(1<<len(V))-1,[])
L=[]
for ax in range(3):
 G=collections.defaultdict(list);p='uvw'[ax];P=['uvw'[i]for i in range(3)if i!=ax]
 for h,v in enumerate(O[p]):G[bt(v)].append(h)
 T=set(tuple(sorted((u,v,u^v)))for u,v in itertools.combinations(G,2))
 H=set()
 for u,v,w in T:
  I=sorted(G.get(u,[])+G.get(v,[])+G.get(w,[]))
  H.update(h for h in itertools.combinations(I,4)if len(set(bt(O[p][i])for i in h))>=2)
 # Unit literals with both frozen factors visible conflict on that coordinate pair.
 R=[[mask(i for i,v in enumerate(O[s])if (v[j]%2 if a.field=='F2' else v[j]))for j in range(len(O[s][0]))]for s in P]
 done=[];bad=[]
 for h in sorted(H):
  B=[[bt([O[s][i][j]for i in h])for j in range(len(O[s][0]))]for s in P]
  # Search over modular helper bases. A Q certificate also checks equality of rational and binary
  # helper spans; no claim is made for omitted bad cases.
  Y=solve(B,R,mask(h))
  if Y:
   assert all(not(R[0][i]&R[1][j]&~mask(h))for i,j in itertools.product(*Y))
   assert all(len(basis(B[k][i]for i in Y[k]))==len(basis(B[k]))for k in range(2))
   done.append([h,Y])
  else:bad.append(h)
 print(ax,a.field,'families',len(H),'literal separators',len(done),'residual',len(bad),flush=True)
 L.append(dict(axis=ax,field=a.field,closed=done,remaining=bad))
with open(f'FMM-A734-four-pencil-literal-separation-{a.field}.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
