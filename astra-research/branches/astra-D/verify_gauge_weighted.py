"""Small exact verifier: 38 disjoint contractions, no NumPy, no matching solver."""
import json,math
from pathlib import Path
from fractions import Fraction as F

def val3(x):
    if not x:return 10000
    a,b=x.numerator,x.denominator
    e=0
    while a%3==0:a//=3;e+=1
    while b%3==0:b//=3;e-=1
    return e
def matrix(v,r,c):
    assert len(v)==r*c
    return [list(map(F,v[c*i:c*(i+1)])) for i in range(r)]
def mul(A,B):
    assert len(A[0])==len(B)
    return [[sum(x*y for x,y in zip(a,b,strict=True)) for b in zip(*B,strict=True)] for a in A]
def tr(A):return sum(r[i] for i,r in enumerate(A))
x=json.loads(Path('../../../.local/ref/matmul/7x7x9_m313_Q.json').read_text())
raw=Path('../../../.local/ref/matmul/7x7x9_m313_Q.json').read_bytes()
J=json.loads(Path('gauge_weighted_matching_result.json').read_text())
import hashlib
assert hashlib.sha256(raw).hexdigest()==J['sha']
m,n,p=x['n'];U=[matrix(v,m,n) for v in x['u']];V=[matrix(v,n,p) for v in x['v']];W=[matrix(v,p,m) for v in x['w']]
# Work on the actual rational coordinates, not on normalised integer factors.
T=[min(val3(a) for row in u for a in row)+min(val3(a) for row in v for a in row)+min(val3(a) for row in w for a in row)
   for u,v,w in zip(U,V,W,strict=True)]
used=set();split=0;connected=0
for i,j,(cost,a,b,conn,formula) in J['disjoint_pairs']:
    assert i not in used and j not in used and i!=j
    u=(i,j);y=mul(mul(U[i],V[u[a]]),W[u[b]]);z=mul(mul(U[j],V[u[1-a]]),W[u[1-b]])
    q=tr(mul(y,z)) if conn else tr(y)*tr(z)
    assert q==F(formula) and val3(q)==cost==T[i]<0 and T[j]==0
    used.update((i,j));connected+=conn;split+=not conn
assert len(used)==76 and sum(x<0 for x in T)==38
assert -sum(z[0] for _,_,z in J['disjoint_pairs'])==-sum(min(t,0) for t in T)==48
print(json.dumps(dict(disjoint_pairs=38,connected=connected,split=split,minimum_dirty_under_any_global_basis_change=38,
    minimum_total_3adic_deficit_under_any_global_basis_change=48)))
