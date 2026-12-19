#!/usr/bin/env python3
"""Independent linear-equation audit of the two-mode commutant dimensions."""
from itertools import product,combinations_with_replacement
import json


def end_dim(S):
    U=[(s,h,i)for s,(a,b,c)in enumerate(S) for h,i in product(range(a),range(b))]
    V=[(s,h,i)for s,(a,b,c)in enumerate(S) for h,i in product(range(a),range(c))]
    uid={x:i for i,x in enumerate(U)};vid={x:i for i,x in enumerate(V)}
    nu,nv=len(U),len(V);z=nu**2+nv**2
    parent=list(range(z+1))
    def root(x):
        while x!=parent[x]:
            parent[x]=parent[parent[x]];x=parent[x]
        return x
    def equate(x,y):
        x,y=root(x),root(y)
        if x!=y:parent[x]=y
    # P on U; Q on V. Equality QM=MP for each independent matrix unit.
    for s,(a,b,c)in enumerate(S):
        for i,j in product(range(b),range(c)):
            for h in range(a):
                yi=uid[s,h,i];xy=vid[s,h,j]
                for x,(t,hh,l) in enumerate(V):
                    q=nu**2+x*nv+xy
                    p=uid[s,hh,i]*nu+yi if t==s and l==j else z
                    equate(p,q)
                for y,(t,hh,l) in enumerate(U):
                    if t!=s or l!=i:equate(uid[s,h,i]*nu+y,z)
    D=len(set(root(i)for i in range(z+1)))-1
    assert D==sum(a*a for a,b,c in S)
    return D


def dims(S):
    return [sum(a*b for a,b,c in S),sum(a*c for a,b,c in S),sum(b*c for a,b,c in S)]


def ex(S,T):
    src,tgt=dims(S),dims(T)
    assert src[:2]==tgt[:2] and src[2]>=tgt[2]
    return dict(source=S,target=T,source_dimensions=src,target_dimensions=tgt,
                source_symmetry=end_dim(S),target_symmetry=end_dim(T))


def run():
    fail1=ex([(4,7,7)],[(2,2,12),(2,12,2)])
    fail2=ex([(5,11,10)],[(3,5,10),(4,10,5)])
    fail3=ex([(2,11,11)],[(1,2,8),(1,2,8),(1,8,2),(1,8,2),(1,2,2)])
    pos=ex([(2,7,9)],[(4,2,1),(2,3,7)])
    assert fail1["target_symmetry"]<fail1["source_symmetry"]
    assert fail2["target_symmetry"]==fail2["source_symmetry"]
    assert fail3["target_symmetry"]>fail3["source_symmetry"]
    # Unit-matrix commutation equations use only difference/equal-zero rows,
    # hence these checked dimensions apply in any characteristic.
    shapes=list(product(range(1,4),range(1,4),range(1,4)))
    checked=sum(1 for S in combinations_with_replacement(shapes,2) if end_dim(S))
    return dict(small_arrow_systems=checked,smaller_commutant=fail1,
                equal_semisimple_nonisomorphic=fail2,
                larger_diagonal_target=fail3,exact_constructible=pos)


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
