from collections import Counter
from itertools import product
import json

W = ((10,68,304),(10,132,289),(129,33,84),(385,80,12))
N = {(1,2,8),(2,2,2),(2,2,6),(3,0,7)}
A = tuple(tuple(tuple((-1 if (s,a,k) in N else 1)*((m>>k)&1)
                     for k in range(9)) for a,m in enumerate(bank))
          for s,bank in enumerate(W))
assert all(A[s][a][k] == -1 for s,a,k in N)
assert sum(x!=0 for B in A for M in B for x in M) == 28
def mul(x,y):
    return tuple(sum(x[3*i+k]*y[3*k+j] for k in range(3))
                 for i in range(3) for j in range(3))

classes = Counter()
cancel = []
wanted = []
for labels in product(range(3),repeat=4):
    a,b,c,d = labels
    target = int(a==c and b==d)
    mats = [B[i] for B,i in zip(A,labels)]
    flat = mul(mul(mats[0],mats[1]),mul(mats[2],mats[3]))
    trace = flat[0] + flat[4] + flat[8]
    terms = []
    for e in product(range(3),repeat=4):
        x = 1
        for i in range(4):
            x *= mats[i][3*e[i-1]+e[i]]
        if x:
            terms.append((e,x))
    assert trace == sum(x for e,x in terms) == target
    assert sorted(x for e,x in terms) == ([1] if target else ([-1,1] if terms else []))
    classes[len(terms)] += 1
    if target:
        wanted.append((labels,terms))
    elif terms:
        cancel.append((labels,terms))
assert classes == Counter({0:64,1:9,2:8})
assert [''.join(map(str,x)) for x,_ in cancel] == '0010 0021 0220 1122 1202 1220 2110 2201'.split()
print(json.dumps(dict(width=3,checks=81,hidden_paths_checked=81**2,
                      signs=sorted(N),local_entries=28,
                      desired=wanted,canceled=cancel),sort_keys=True))
