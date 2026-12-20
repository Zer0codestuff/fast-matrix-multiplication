from binary425_D240_order4_invariant_linear_obstruction import *
from itertools import combinations
def orth(basis,cov):return not any((a&w).bit_count()%2 for a,w in product(basis,cov))
def physical(Ps,gpower,restrict):
 # Pick one linear basis vector per Jordan orbit with invariant tests
 # appropriate to preserve the standard input/output pair. A block yields
 # its ordinary p^s-fixed dimension if fully fixed; otherwise source/target
 # paired tests can be zero. Matrix flattening test below makes no choice.
 return 0
out=[]
for d in json.loads(Path('binary425-D240-C4-invariant-linear-obstruction.json').read_text()):
 Ps=d['partitions'];G=axes(*[jordan(z)for z in Ps]);S=[compose(X,X)for X in G]
 K={1:[invariants(add(X,cols_id(n)))for X,n in zip(G,DS)],
    2:[invariants(add(X,cols_id(n)))for X,n in zip(S,DS)],
    4:[cols_id(n)for n in DS]}
 R={1:[invariants(add(transpose(X,n),cols_id(n)))for X,n in zip(G,DS)],
    2:[invariants(add(transpose(X,n),cols_id(n)))for X,n in zip(S,DS)]}
 inequalities=[]
 for level in (1,2):
  for remaining in (1,2,3):
   for axes0 in combinations(range(3),remaining):
    LL=[R[level][l]if l in axes0 else cols_id(n)for l,n in enumerate(DS)]
    F=test_restriction(LL);lb=max(F)
    # With all three projected, a longer orbit is zero if its whole list has
    # period level. With only two projected, combine equal input slots into
    # one new third-leg coefficient, yielding min(orbit length, level).
    if remaining==1:continue
    V=[]
    for size in (1,2,4):
     if any(orth(K[size][l],LL[l])for l in axes0):c=0
     elif size>level and remaining==3:c=0
     else:c=min(size,level)
     V.append(c)
    if lb:inequalities.append(dict(level=level,axes=axes0,lower=lb,coeffs=V,flat=F))
 C=[]
 for a in range(33):
  for b in range(17):
   for c in range(9):
    n=a+2*b+4*c
    if n>32:continue
    M=sum((1<<i)for i,x in enumerate((a,b,c))if x)
    if not d['span_T_membership'].get(str(M),False):continue
    if any(sum(x*y for x,y in zip((a,b,c),z['coeffs']))<z['lower']for z in inequalities):continue
    C.append([a,b,c])
 pure=[0,0,8]in C
 out.append(dict(partitions=Ps,upper32_candidates=C,pure_8=pure,inequalities=inequalities))
 print(Ps,'survives candidates',len(C),'pure8',pure,'strongest',sorted(inequalities,key=lambda q:q['lower'],reverse=True)[:2],flush=True)
Path('binary425-D241-C4-compressed-orbit-tests.json').write_text(json.dumps(out,indent=2)+'\n')
print('Summary',sum(bool(x['upper32_candidates'])for x in out),sum(x['pure_8']for x in out))
