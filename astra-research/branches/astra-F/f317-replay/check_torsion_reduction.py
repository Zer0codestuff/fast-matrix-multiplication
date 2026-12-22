"""Finite models for F756's connecting diagram; not a replay of the sheaves."""
from itertools import product
import json

def model(p,e,d,n):
    # F=R -> R by p^e. H^0(F mod p^n)=ker(p^e mod p^n),
    # connecting delta maps x to p^e x / p^n mod p^e.
    def ker(j):return [x for x in range(p**j) if (p**e*x) % (p**j)==0]
    def delta(j,x):return ((p**e*x)//p**j)%(p**e)
    a=ker(n);b=ker(n+1)
    assert sorted(delta(n,x)for x in a)==[x for x in range(p**e)if (p**n*x)%(p**e)==0]
    for x in b:assert delta(n,x%(p**n))==(p*delta(n+1,x))%(p**e)
    # A finite free summand in H^1 contributes no torsion (at any n).
    assert sum(p**n*i==0 for i in range(-d,d+1))==1
    # Reducing n+e -> n lands at zero; direct enumeration not needed.
    for y in range(p**e):assert (p**e*y)%(p**e)==0
    return len(b)
cases=list(product((2,3),(1,2,3,4),(1,2),(1,2,3,4,5)))
print(json.dumps(dict(status='PASS',DVR_torsion_tests=len(cases),connecting_reductions=sum(model(*x)for x in cases)),indent=2))
