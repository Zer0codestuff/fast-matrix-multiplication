#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f247-replay'/'check_f247.py'
exec(compile(src.read_text().split('def bitvec',1)[0],str(src),'exec'))
import json
def comp(s,k):
    if k==1:yield (s,);return
    for a in range(s+1):
        for x in comp(s-a,k-1):yield (a,)+x
m=5;r=29;n=3*m;C=2*n-r;wsum=11*r-21*n
A=[1,2,4,3,6,7,5]
def orbit(w):
    return sorted({tuple(w[(i*e+j)%7] for i in range(7)) for j in range(7) for e in [1,2,4]})
out=[];total=0
for w in comp(wsum,7):
    h=[-w[i]+w[(i+1)%7]+w[(i+2)%7]+w[(i+4)%7] for i in range(7)]
    if any(x%2 or x< -2*C for x in h):continue
    s=[C+x//2 for x in h]
    rr=[C+(sum(s[j] for j,u in enumerate(A) if trace(gmul(a,u))))//2 for a in A]
    assert sum(rr)==r
    for i,a in enumerate(A):
        assert rr[i]+w[(-i)%7]==sum(s[A.index(gmul(ginv(a),u))] for u in [3,5,7])
    total+=1;orb=orbit(w)
    if w!=orb[0]:continue
    out.append(dict(slack=w,defects=s,multiplicities=rr,orbit=len(orb)))
assert total==sum(item['orbit'] for item in out)==28 and len(out)==2
print(json.dumps(dict(status='PASS',labelled=total,orbits=out),indent=2))
