#!/usr/bin/env python3
"""Replay connected-pair catalyst cancellation and a strict-profile no instance."""
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product
import json
from catalyst_radical import dims, sumsquares, measure


def pair_connected(S, dims0):
    for i,j in ((0,1),(1,2),(2,0)):
        U=[(0,k)for k in range(dims0[i])]
        V=[(1,k)for k in range(dims0[j])]
        graph={z:set()for z in U+V}
        for e in S:
            a,b=(0,e[i]),(1,e[j])
            graph[a].add(b);graph[b].add(a)
        vis={U[0]};queue=[U[0]]
        for x in queue:
            for y in graph[x]-vis:vis.add(y);queue.append(y)
        if vis!=set(graph):return False
    return True


def aut(S, D):
    cnt=0
    M=[Counter(x[i]for x in S)for i in range(3)]
    for P in product(*(permutations(range(d)) for d in D)):
        trans={tuple(P[i][x[i]]for i in range(3))for x in S}
        if trans!=S:continue
        cnt+=1
        for i in range(3):
            assert all(M[i][k]==M[i][P[i][k]]for k in range(D[i]))
    return cnt


def weight_w():
    W={(1,0,0),(0,1,0),(0,0,1)}
    # All pair labels used by the three scalar products are independent.
    desired={(0,0,1),(0,1,0),(1,0,0)}
    A={(i,j)for i,j,k in desired};B={(j,k)for i,j,k in desired}
    C={(k,i)for i,j,k in desired}
    seen=[];avg={}
    def w0(x):
        i,j,k=x
        return sum(z==(0,0)for z in ((i,j),(j,k),(k,i)))-1
    for i,j,k in product(range(2),repeat=3):
        if (i,j)not in A or (j,k)not in B or (k,i)not in C:continue
        vals=[w0((i,j,k))+sum(3*z-1 for z in e)for e in W]
        assert min(vals)>=0
        assert (max(vals)==0)==((i,j,k)in desired)
        avg["".join(map(str,(i,j,k)))]=str(F(sum(vals),len(vals)))
        seen+=vals
    assert len(seen)==12 and Counter(seen)=={0:9,2:3}
    return dict(catalyst_graded_coefficients=len(seen),averages=avg)


def no_case(n):
    S=[(n,n,n)]*4
    T=[(n,n-1,n),(n,n+1,n),(n,n,n-1),(n,n,n+1)]
    assert dims(S)==dims(T)==(4*n*n,)*3
    assert tuple(y-x for x,y in zip(sumsquares(S),sumsquares(T)))==(0,2,2)
    for p in permutations(range(3)):
        R=measure([tuple(d[i]for i in p)for d in S])
        Q=measure([tuple(d[i]for i in p)for d in T])
        assert R=={F(1):4*n*n} and len(Q)>1
        assert sum(Q.values())==sum(x*y for x,y in Q.items())==4*n*n
    return True


def run():
    catalogue=[
      ({(1,0,0),(0,1,0),(0,0,1)},(2,2,2)),
      ({(i,j,(i+j)%3)for i,j in product(range(3),repeat=2)},(3,3,3)),
      ({(0,0,0),(0,0,1),(0,1,0),(1,0,0)},(2,2,2)),
      (set(product(range(2),range(2),range(3))),(2,2,3))
    ]
    assert all(pair_connected(S,D)for S,D in catalogue)
    assert not pair_connected({(0,0,0),(1,1,1)},(2,2,2))
    return dict(local_catalyst_support_automorphisms=[
                dict(shape=D,support_size=len(S),automorphisms=aut(S,D))for S,D in catalogue],
                weighted_w_replay=weight_w(),
                strict_profile_no_catalyst_families_checked=sum(no_case(n)for n in range(2,301)))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
