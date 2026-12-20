"""Close one-sided native couplings with exact two-slice substitution certificates."""
import json,itertools,collections
F=json.load(open('FMM-A717-two-helper-native-contact-shadow.json'))
G=json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
def mask(X):return sum(1<<j for j in X)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def basisR(V):
 B={}
 for i,x in enumerate(V):
  t=1<<i
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,t);break
   y,v=B[k];x^=y;t^=v
 return B
def red(x,B):
 y=0
 for k,(v,t) in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v;y^=t
 return x,y
def raw(v):return mask(i for i,x in enumerate(v)if x%2)
L=[]
for C in F:
 b=C['block'];a=C['axis'];k,l=[i for i in range(3)if i!=a];axes=['uvw'[i]for i in [k,l]];z='uvw'[a];D=[len(O[p][0])for p in axes]
 W=next(q for q in G if [q['block'],q['free_axis']]==[b,a]);S={i:(mask(u),mask(v))for i,u,v in W['reduced_anchor_pair_factors']}
 best=[];fail=[]
 for R in C['records']:
  if R['pure']:continue
  h=R['helpers'];E=[[[raw(O[k][i]),S[i][j]]for i in h]for j,k in enumerate(axes)]
  h2=[q['support']for q in R['contacts']]
  claims=[]
  for j in range(2):
   jj=1-j
   # To kill the whole added tensor, keep native factors on axis j and annihilate pure helper factors there.
   B0=basisR([x for x,v in E[j]]);pure=True
   for H in h2:
    V=[0]*D[jj]
    for i in H:
     w=raw(O[axes[j]][i])
     for p in bits(raw(O[axes[jj]][i])):V[p]^=w
    if any(red(x,B0)[0]for x in V):pure=False;break
   if not pure:continue
   B1=basisR([v for x,v in E[jj]])
   eq=[]
   for b0 in range(1,4):
    # For exterior covector b0 on the other axis, each adjustable contact provides one vector.
    def take(i):
     q,t=red(S[i][jj],B1)
     return (t&b0).bit_count()%2
    P=[xsum(raw(O[axes[j]][i])for i in H if take(i))for H in h2]
    B2=basisR(P)
    nonzero=[]
    for t0 in range(len(O[z][0])):
     x=xsum(raw(O[axes[j]][i])for i in h if take(i)and O[z][i][t0]%2)
     r,_=red(x,B2)
     if r:nonzero.append((t0,r))
    if nonzero:eq.append([b0,*nonzero[0]])
   if len(eq)==3:claims.append(dict(kill_pure_helper_axis=axes[j],covector_witnesses=eq))
  if claims:best.append(dict(helpers=h,claims=claims))
  else:fail.append(h)
 print(b,a,'coupled',C['coupled'],'universal sided proofs',len(best),'residual',len(fail),fail,flush=True)
 L.append(dict(block=b,axis=a,claims=best,open_helpers=fail))
with open('FMM-A718-two-helper-one-sided-substitution.json','x')as file:json.dump(L,file,separators=(',',':'));file.write('\n')
