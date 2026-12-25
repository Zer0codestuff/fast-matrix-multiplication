import itertools,json,random
random.seed(5)
# GF(8) mod x^3+x+1
def mul(a,b):
 z=0
 while b:
  if b&1:z^=a
  a<<=1
  if a&8:a^=11
  b>>=1
 return z
forest=0
for bit in range(3):
 for a in range(1,8):
  for v in (0,1):
   assert sum(((mul(a,b)>>bit)&1)==v for b in range(1,8))<=4
   forest+=1
# path/star 4-vertex forests all input factors nonzero
for t in range(50):
 edges=[(0,0),(0,1),(1,1)]
 bits=[random.randrange(3)for _ in edges];val=[random.randrange(2)for _ in edges]
 ok=0
 for a,b,c,d in itertools.product(range(1,8),repeat=4):
  U=[a,b];V=[c,d]
  ok+=all(((mul(U[i],V[j])>>z)&1)==w for (i,j),z,w in zip(edges,bits,val))
 assert ok<=7*4**3;forest+=1
parity=0
for n in range(1,8):
 for k in range(1,n+1):
  U=[[random.randrange(2)for _ in range(k)]for i in range(n)]
  V=[[random.randrange(2)for j in range(n)]for _ in range(k)]
  L=[[random.randrange(2)for _ in range(k)]for i in range(n)]
  R=[[random.randrange(2)for j in range(n)]for _ in range(k)]
  for i in range(n):
   for j in range(n):
    z=sum(U[i][a]*R[a][j]+L[i][a]*V[a][j]for a in range(k))
    assert z%2==sum((U[i][a]&R[a][j])^(L[i][a]&V[a][j])for a in range(k))%2
    parity+=1
for a,b in itertools.product((0,1),repeat=2):assert (((1+2*a)*(1+2*b))>>1)&1==a^b
print(json.dumps({"nonzero_field_forest_bit_bounds":forest,"normal_integer_signal_parity_cells":parity,"positive_rank1_xor":4},sort_keys=True))
