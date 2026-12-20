"""Recompute the dimensions for every zero-sector certificate with independent low-pivot GF(2)."""
import functools,json
F=json.load(open('FMM-A805-zero-sector-rigidity.json'));I=F['packet']
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));D=[49,63,63]
T=[[sum((y&1)<<i for i,y in enumerate(x))for x in O[k]]for k in 'uvw']
def rx(V):return functools.reduce(int.__xor__,V,0)
def rr(V):
 p={}
 for x in V:
  while x:
   b=x&-x
   if b in p:x^=p[b]
   else:p[b]=x;break
 return p
def quo(x,B):
 for b,z in sorted(B.items()):
  if x&b:x^=z
 return x
def tens(x,y,d):
 z=0
 while x:
  b=x&-x;x^=b;z^=y<<((b.bit_length()-1)*d)
 return z
P=[rr(T[k][i]for i in I)for k in range(3)]
Q=[[quo(x,B)for x in V]for V,B in zip(T,P)]
for k in range(3):
 i,j=[x for x in range(3)if x!=k]
 assert len(rr(tens(u,v,D[j])for u,v in zip(T[i],T[j])))==313
stats={}
for C in F['certificates']:
 H=C['helpers'];a,b,c=[C['mode_'+key]for key in ('force','sacrifice','kill')]
 assert len(rr(Q[b][i]for i in H))==len(H)-1
 assert len(rr(Q[c][i]for i in H))==len(rr(T[c][i]for i in H))
 # Transposed shape, and span comparison rather than the stored violating coordinate.
 L=[tens(T[c][i],Q[a][i],D[a])for i in H]
 D0=[rx(v for v,i in zip(L,H)if (Q[b][i]>>j)&1)for j in range(D[b])]
 D1=[rx(v for v,i in zip(L,H)if ((T[b][i]^Q[b][i])>>j)&1)for j in range(D[b])]
 assert len(rr(D0+D1))>len(rr(D0))
 stats[len(H)]=stats.get(len(H),0)+1
assert stats=={4:15,5:36}
print('independent exact GF2 zero-sector replay',stats)
