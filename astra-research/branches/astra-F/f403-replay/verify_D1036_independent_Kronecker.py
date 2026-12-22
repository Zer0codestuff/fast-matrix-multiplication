from pathlib import Path
from itertools import product
import json, hashlib
P=Path(__file__).resolve().parent
D=P.parent.parent/'astra-D'
pp=D/'verify-D1036-DPS48-universal-exceptional-unit-rank48.json'
pg=D/'verify-D1036-DPS48-golden-integer-rank48.json'
pin='acf56ad8399b11811ada2a2dff03b91df5bc02ba580cbb1cb1cff6639eb9fdac'
pin2='b63d51ea775d44b95f280fd037dcc3f7de37e18decc0f13ce42cfa7502a14881'
assert hashlib.sha256(pp.read_bytes()).hexdigest()==pin
assert hashlib.sha256(pg.read_bytes()).hexdigest()==pin2
T=json.loads(pp.read_text())['slot_factors'];G=json.loads(pg.read_text())['slot_factors']
assert len(T)==len(G)==48 and all(len(s)==3 and all(len(v)==16 for v in s) for s in T+G)
assert all(type(a)==type(b)==int and a>=0 and b>=0 and all(type(x)==int for x in p)
           for s in T for v in s for a,b,p in v)
assert all(type(a)==type(b)==int for s in G for v in s for a,b in v)
assert all(any(any(p) for _,_,p in v) for s in T for v in s)
assert all(any(a or b for a,b in v) for s in G for v in s)
A=[max(s[i][j][0] for s in T for j in range(16)) for i in range(3)]
B=[max(s[i][j][1] for s in T for j in range(16)) for i in range(3)]
assert list(zip(A,B))==[(3,2),(0,0),(0,0)]
degree=max(sum(max(len(p)-1+A[i]-a+B[i]-b for a,b,p in v if p) for i,v in enumerate(s)) for s in T)
bound=sum(prodmax for prodmax in ( 
    (lambda W: W[0]*W[1]*W[2])([max(sum(abs(x) for x in p)*2**(B[i]-b) for a,b,p in v) for i,v in enumerate(s)])
    for s in T)) + 2**sum(B)
# Each coefficient is bounded by the l1 norm. Integer evaluation zero at t>bound
# then implies coefficients vanish one by one using base reduction, no interpolation assumption.
t=bound+2
def ev(U,q):
    acc=0
    for a in reversed(U):acc=acc*q+a
    return acc
W=[[[ev(p,t)*t**(A[i]-a)*(t-1)**(B[i]-b) for a,b,p in v] for i,v in enumerate(s)] for s in T]
D0=t**sum(A)*(t-1)**sum(B)
boundspecial=max(sum(abs(x) for x in p)*2**(a+max(0,len(p)-1+a+b)) for s in T for v in s for a,b,p in v)
M=max(abs(z) for s in G for v in s for ab in v for z in ab)
# Quotient t^2=t+1 has nonnegative Fibonacci coefficients t^j, l1 ≤ 2^j.
# A golden triple product l1 bound is (|a|+|b|*2)^3 ≤ (3M)^3.
boundgold=max(boundspecial+2*M,48*(3*M)**3+1)
x=4*boundgold+10
Q=x*x-x-1
assert boundgold*(x+1)<Q and boundgold<x
Gv=[[[a+b*x for a,b in v] for v in s] for s in G]
for S,H in zip(T,Gv):
    for V,U in zip(S,H):
        for (a,b,p),z in zip(V,U):
            assert (ev(p,x)*(x-1)**a*x**b-z)%Q==0
for a,b,c in product(range(16),repeat=3):
    i,j=divmod(a,4);j2,k=divmod(b,4);k2,i2=divmod(c,4)
    want=int(i==i2 and j==j2 and k==k2)
    assert sum(s[0][a]*s[1][b]*s[2][c] for s in W)==want*D0
    assert (sum(s[0][a]*s[1][b]*s[2][c] for s in Gv)-want)%Q==0
out={'status':'PASS','localized_source':pin,'golden_source':pin2,
    'unit_denominator_exponents':list(zip(A,B)),'clear_polynomial_coefficient_bound':bound,
    'clear_polynomial_degree_bound':degree,'independent_integer_evaluation_t':t,
    'golden_isolated_bound':boundgold,'golden_evaluation_base':x,'golden_evaluation_modulus':Q,
    'localized_and_golden_active_products':[48,48],'universal_poly_tensor_coefficients':4096,
    'golden_integer_tensor_coefficients':4096,'matched_golden_specializations':2304}
print(json.dumps(out,indent=2))
(P/'result.json').write_text(json.dumps(out,indent=2)+'\n')

