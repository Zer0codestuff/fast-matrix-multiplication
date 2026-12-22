"""Independent integer Brent verification, no shared D code."""
import json,hashlib,itertools
from pathlib import Path
src=Path('../astra-D/verify-D1041-DPS48-all-ring-rank336.json')
raw=src.read_bytes()
digest=hashlib.sha256(raw).hexdigest()
assert digest=='cc080bcd0cf61be9b7501c0a78fd3799750678373cd397e2260476341f6982b2'
d=json.loads(raw)
assert d['denominator']==1
F=d['term_factors']
assert len(F)==336
r=8
s=r*r
Y=[0]*(s*s*s)
visits=0
for term in F:
    assert len(term)==3 and all(len(w)==s for w in term)
    assert all(type(z)==int for w in term for z in w) and all(any(w) for w in term)
    A,B,C=[[(i,z)for i,z in enumerate(w)if z]for w in term]
    visits+=len(A)*len(B)*len(C)
    for (i,u),(j,v) in itertools.product(A,B):
        off=(i*s+j)*s
        a=u*v
        for k,w in C:Y[off+k]+=a*w
bad=[]
for a,b,c in itertools.product(range(s),repeat=3):
    i,j=divmod(a,r);j1,k=divmod(b,r)
    expected=int(j==j1 and c==i*r+k)
    observed=Y[(a*s+b)*s+c]
    if observed!=expected:bad.append([a,b,c,expected,observed])
assert not bad
value=dict(sha256=digest,terms=len(F),exact_integer_checks=len(Y),disagreements=len(bad),nonzeros=sum(bool(v)for v in Y),scatter_visits=visits,coefficient_max=max(abs(x)for t in F for w in t for x in w))
with open('FMM-A1952-D1041-independent-Brent-result.json','x')as file:json.dump(value,file,indent=2)
print(value)
