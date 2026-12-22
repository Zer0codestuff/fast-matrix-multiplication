from itertools import product,combinations
from collections import defaultdict, Counter, deque
import json

D=3
def atom(a,b,c):
    return sum(1 << (i*D*D+j*D+k)
               for i,j,k in product(range(D),repeat=3)
               if (a>>i)&(b>>j)&(c>>k)&1)
def xs(seq):
    s=0
    for v in seq:s^=v
    return s
def mk(x):
    y=x
    reps=[
        (1|(x<<2),5,1), (6,2|(y<<2),1),
        (4,1,2|x), (2,4,4|y)
    ]
    return tuple(sorted(atom(*t) for t in reps))
rank_one={atom(*p):p for p in product(range(1,8),repeat=3)}
C0,C1=mk(0),mk(1)
target=xs(C0)
assert xs(C1)==target and C0!=C1
pair=defaultdict(list)
for u,v in combinations(rank_one,2):pair[u^v].append((u,v))
assert target not in rank_one and target not in pair
assert all(not any(u not in e for e in pair.get(target^u,())) for u in rank_one)
solutions=set()
for k,P in pair.items():
    for a,b in P:
      for c,d in pair.get(k^target,()):
        if len({a,b,c,d})==4: solutions.add(tuple(sorted((a,b,c,d))))
assert C0 in solutions and C1 in solutions
lookup=defaultdict(list)
for i,s in enumerate(sorted(solutions)):
    for leftover in combinations(s,2):lookup[leftover].append(i)
S=sorted(solutions)
neighbours=[set() for _ in S]
def elementary(s,t):
    old=sorted(set(s)-set(t))
    new=set(t)-set(s)
    if len(old)!=2 or len(new)!=2:return False
    a,b=(rank_one[x] for x in old)
    for k in range(3):
       if a[k]!=b[k]:continue
       i,j=[d for d in range(3) if d!=k]
       for sw in (False,True):
          if sw:i,j=j,i
          cc=list(a);cc[j]=b[j]
          cross=atom(*cc)
          if {old[0]^cross,old[1]^cross}==new:return True
    return False
for items in lookup.values():
    for a,b in combinations(items,2):
        assert elementary(S[a],S[b]),(S[a],S[b])
        neighbours[a].add(b);neighbours[b].add(a)
todo=set(range(len(S))); cc=[]
while todo:
    i=todo.pop(); reach={i}; wave=[i]
    while wave:
        for j in neighbours[wave.pop(0)]-reach:
            reach.add(j);todo.remove(j);wave.append(j)
    cc.append(reach)
i,j=(S.index(s) for s in (C0,C1))
assert all(not (i in c and j in c) for c in cc)
print(json.dumps({'base':'F2','shape':[3,3,3],'min_rank':4,'atom_count':len(rank_one),
                  'all_min_formula_count':len(S),'elementary_edges':sum(map(len,neighbours))//2,
                  'component_size_histogram':dict(Counter(map(len,cc))),
                  'canonical_component_sizes':[next(len(c) for c in cc if k in c) for k in (i,j)],
                  'both_canonical_parameters_on_one_full_affine_line':True},indent=2))
