from itertools import product,combinations
from collections import defaultdict, Counter
import json
p=3
def atom(a,b,c):
    return tuple((a[i]*b[j]*c[k])%p for i,j,k in product(range(2),range(2),range(3)))
def add(x,y):return tuple((a+b)%p for a,b in zip(x,y))
def sub(x,y):return tuple((a-b)%p for a,b in zip(x,y))
def triple(a,b,c):return add(add(a,b),c)
def flip_adj(a,b):
    return len(set(a)-set(b))==2
A_all=list(product(range(3),repeat=2))[1:]
C_all=list(product(range(3),repeat=3))[1:]
a0,a1=(1,0),(0,1)
a_plus,a_minus=(1,1),(1,2)
e0,ex,ey=(1,0,0),(0,1,0),(0,0,1)
T=add(triple(atom(a0,a0,e0), atom(a1,a1,e0), atom(a1,a0,ex)),atom(a0,a1,ey))
a,b= [tuple(sorted(t)) for t in ((
    atom(a_plus,a_plus,(2,0,2)),atom(a_minus,a_minus,(2,0,1)),atom(a1,a0,(0,1,2))),
   (atom(a_plus,a_plus,(2,2,0)),atom(a_minus,a_minus,(2,1,0)),atom(a0,a1,(0,2,1))))]
assert triple(*a)==triple(*b)==T and a!=b
U=dict()
for x,y,z in product(A_all,A_all,C_all):U[atom(x,y,z)]=(x,y,z)
P=defaultdict(list)
for x,y in combinations(U,2):P[add(x,y)].append((x,y))
assert T not in U and T not in P
sols={tuple(sorted((x,y,z))) for x in U for y,z in P.get(sub(T,x),()) if x!=y and x!=z}
def ray(x):
    l=next(a for a in x if a)
    return tuple(a*pow(l,-1,3)%3 for a in x)
def readbacks(L):
   C=[U[x][2] for x in L]
   out=set()
   for ex,ey in product(range(3),repeat=2):
      dead=[(c[1],c[2]) for c in C if (c[0]+ex*c[1]+ey*c[2])%3==0]
      if len(dead)==2 and (dead[0][0]*dead[1][1]-dead[0][1]*dead[1][0])%3:
         out.add((ex,ey))
   return out
for X in [a,b]:
    assert X in sols
    assert all(len({ray(U[x][k]) for x in X})==3 for k in range(3))
    assert not any(flip_adj(X,L) for L in sols)
    assert readbacks(X)=={(1,1),(2,2)}
cnt=Counter(tuple(sorted(readbacks(L))) for L in sols)
print(json.dumps({'base':'F3','shape':[2,2,3],'min_rank':3,'distinct_atoms':len(U),
                  'all_min_formula_count':len(sols),
                  'two_distinct_isolated_lists_readbacks':list(sorted(readbacks(a))),
                  'matching_readback_set_is_not_complete_on_arbitrary_min_lists':True,
                  'counts_by_readbacks':[(k,v) for k,v in sorted(cnt.items())]},indent=2))
