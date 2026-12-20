from itertools import product
def basis(g,n):
 p=[0]*n
 for x in g:
  while x:
   k=x.bit_length()-1
   if p[k]:x^=p[k]
   else:p[k]=x;break
 for k in range(n):
  if p[k]:
   for i in range(k+1,n):
    if p[i]>>k&1:p[i]^=p[k]
 return tuple(x for x in p if x)
P={()}
for _ in range(4):P|={basis((*s,x),4)for s in P for x in range(1,16)}
assert len(P)==67
U=set()
for a,b,c in product(P,repeat=3):
    K=basis((*a,*(x<<4 for x in b),*(x^(x<<4)for x in c)),8)
    if len(K)==4:U.add(K)
assert len(U)==18503
print('independent ray-tuple projected B3 count',len(U),'from',len(P)**3,'left/right/diagonal strip triples')
