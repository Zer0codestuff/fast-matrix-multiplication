"""Independent finite check of the rank-one off-diagonal plane geometry, binary 2x2 blocks.

No classification of matrix pencils: only rank-one 4x4 matrices and exact XOR.
For h >= 4 a basis drawn from the projected atoms needs at most h terms.
For h = 3 check any three possible fully mixed terms in every plane and
allow every possible one-sided cross direction of that plane simultaneously.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

def add_rank(A):
    B={}
    for x in A:
        while x:
            k=x.bit_length()-1
            if k not in B:
                B[k]=x
                break
            x^=B[k]
    return len(B)
def dyad(a,b):
    return sum(1<<(2*i+j) for i in range(2) for j in range(2) if a>>i&1 and b>>j&1)
def mrank(z):return add_rank([z&3,z>>2])
atoms=[]
off=set()
single=set()
for a,b in product(range(1,16),repeat=2):
    a0,a1=a&3,a>>2;b0,b1=b&3,b>>2
    x=dyad(a0,b1); y=dyad(a1,b0); c=x|(y<<4)
    if c:off.add(c)
    if x and y:
        atoms.append((c,dyad(a0,b0),dyad(a1,b1)))
    elif c:
        single.add(c)
planes={tuple(sorted((x,y,x^y))) for x,y in combinations(off,2)}
cnt=Counter()
for plane in sorted(planes):
    F=[a for a in atoms if a[0] in plane]
    S=[s for s in plane if s in single]
    d=sum(add_rank(a[k] for a in F) for k in (1,2))
    cnt['plane_dim_sum_'+str(d)]+=1
    assert d<=4
    for A in combinations(F,3):
        cnt['triple']+=1
        if sum(add_rank(a[k] for a in A) for k in (1,2))<=3:
            cnt['triple_basis']+=1
            continue
        L=[a[0] for a in A]+S
        dr=add_rank(L)
        if any(add_rank(L[:i]+L[i+1:])<dr for i in range(3)):
            cnt['triple_inactive']+=1
            continue
        assert not S and dr==2, (plane,A,S)
        assert not (A[0][0]^A[1][0]^A[2][0])
        assert mrank(A[0][1]^A[1][1]^A[2][1])+mrank(A[0][2]^A[1][2]^A[2][2])<=3
        cnt['triple_one_combination']+=1
ans=dict(planes=len(planes),fully_mixed_atoms=len(atoms),one_sided_off_directions=len(single),counts=dict(cnt))
print(json.dumps(ans,sort_keys=True))
with Path('FMM-A885-verify-cross-plane-f2.json').open('x') as out:
    json.dump(ans,out,indent=2,sort_keys=True);out.write('\n')
