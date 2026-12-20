from random import Random
from itertools import combinations
def space(V):
    S={0}
    for v in V:S|={s^v for s in S}
    return S
def check(K,b):
    mask=(1<<b)-1
    def coords(x):return x&mask,x>>b&mask,x>>(2*b)&mask
    def pack(a,c,d):return a|(c<<b)|(d<<(2*b))
    R=space(a^c^d for x in K for a,c,d in [coords(x)] if not a or not c or not d)
    H={a for x in K for a,c,d in [coords(x)] if not d
         for g in range(mask+1) if pack(0,c,g) in K and pack(a,0,g) in K}
    claimed=space(R|H)
    L=[]
    for x in K:
        a,c,d=coords(x)
        if not a or not c:L.extend((x,x|((a^c^d)<<(3*b))))
        if not d:L.extend((x|(a<<(3*b)),x|(c<<(3*b))))
    actual={x>>(3*b) for x in space(L) if x&((1<<(3*b))-1)==0}
    assert claimed==actual and len(actual)<=1<<((len(K).bit_length()-1)*3//2)
for b in (1,2,3):
    allspaces={frozenset({0,1})}
    allspaces={frozenset([0])}|{frozenset([0,x]) for x in range(1,1<<(3*b))}
    for x,y in combinations(range(1,1<<(3*b)),2):
        allspaces.add(frozenset([0,x,y,x^y]))
    for K in allspaces:check(K,b)
    print('dim Q',b,'all dim≤2 syndrome sets',len(allspaces))
r=Random(286)
for b in (2,3,4):
    for _ in range(400):check(space(r.randrange(1,1<<(3*b)) for i in range(4)),b)
print('further 1200 fixed randomized dimension≤4 replays match exactly')
