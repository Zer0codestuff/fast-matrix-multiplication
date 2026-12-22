from collections import Counter
from itertools import product
import json
B=[((0,),(0,),(0,)),((0,),(0,1),(1,)),((0,),(0,2),(2,)),
   ((0,),(0,1,2,3),(3,)),((1,),(1,),(1,3)),
   ((1,2,3),(3,),(3,)),((2,),(2,),(2,3))]
target={t for t in product(range(4),repeat=3) if not(t[0]&~t[1] or t[1]&~t[2])}
assert len(target)==16
def check(b):
    visits=Counter(t for I,K,J in b for t in product(I,K,J))
    assert visits==Counter({t:1 for t in target})
    return sorted(visits)
def mirror(b):
    return [tuple(tuple(x^3 for x in A) for A in box[::-1]) for box in b]
assert check(B)==check(mirror(B))
print(json.dumps(dict(boxes=B, mirrored=mirror(B), dims=[list(map(len,b)) for b in B],
    exact_chains=check(B), symbol_difference_on_tie='1+3^(1-u_I)-2*2^(1-u_I)'),indent=2))
