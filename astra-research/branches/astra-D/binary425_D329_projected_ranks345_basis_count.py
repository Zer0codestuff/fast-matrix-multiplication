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
U={3:set(),4:set(),5:set()}
for a,b,c in product(P,repeat=3):
    K=basis((*a,*(x<<4 for x in b),*(x^(x<<4)for x in c)),8)
    if len(K) in U:U[len(K)].add(K)
assert {d:len(v)for d,v in U.items()}=={3:5610,4:18503,5:23670}
print('independent ray-tuple projected B support count',sorted((d,len(v))for d,v in U.items()),'from',len(P)**3,'left/right/diagonal strip triples')
