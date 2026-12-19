"""Reproduce the exact universal 2 by 2 rank-one probe count formula."""
from itertools import combinations, permutations
from math import ceil
import json
E=list(range(3));rect=[[(i,j) for i in E for j in E if i!=x and j!=y] for x in E for y in E]
cyc=[[(i,j) for i in E for j in E if p[i]!=j] for p in permutations(E)]
def rule(t):
    assert t>=1
    k,j=divmod(t,4)
    if t==1:z=[[1,1,0],[1,1,0],[0,0,0]]
    elif j==0:z=[[0]*3 for _ in E]
    elif j==1:z=[[int(i==j) for j in E] for i in E]
    elif j==2:z=[[int((i==0)==(j==0)) for j in E] for i in E]
    else:z=[[int((i,j)!=(0,0)) for j in E] for i in E]
    return [[v+k for v in r] for r in z]
def brute():
    def partitions(q,k):
        if k==1:yield (q,);return
        for n in range(q+1):
            for v in partitions(q-n,k-1):yield (n,)+v
    incidence=[tuple(3*i+j for i,j in v) for v in rect+cyc]
    data={}
    for t in range(1,7):
        bound=(9*t+3)//4+int(t%4==3 or t==1)
        for q in range(max(1,bound-1),bound+1):
            tested=0;ok=False
            for v in partitions(q,9):
                tested+=1
                if all(sum(v[i] for i in g)>=t for g in incidence):ok=True;break
            assert ok==(q==bound)
            data[f"{t}/{q}"]=[ok,tested]
    return data
def test():
    out=[]
    for t in range(1,129):
        a=rule(t)
        r=min(sum(a[i][j] for i,j in x) for x in rect)
        c=min(sum(a[i][j] for i,j in x) for x in cyc)
        exp=(9*t+3)//4 + int(t%4==3 or t==1)
        assert r>=t and c>=t and sum(map(sum,a))==exp
        if t<=16:out.append(dict(distance=t,checks=exp,rank_one_min=r,invertible_min=c))
    probes=((1,0),(0,1),(1,1));raw=[]
    for i,j in [(0,0),(0,1),(1,0),(1,1)]:raw.append([a[i]*b[j] for a in probes for b in probes])
    for p in [2,3,5,7]:
        tested=0
        import itertools
        for a,b,c,d in itertools.product(range(p),repeat=4):
            if not (a or b or c or d):continue
            bits=[int((u*a+v*b+w*c+x*d)%p!=0) for u,v,w,x in zip(*raw)]
            inds=[(i,j) for i in E for j in E if not bits[3*i+j]]
            if (a*d-b*c)%p:
                assert len(inds)==len({i for i,j in inds})==len({j for i,j in inds})
            assert sum(bits)>=4
            tested+=1
        assert tested==p**4-1
    return {'checks_first_sixteen':out,'symbolic_formula_replayed_to':128,'actual_prime_fields':[2,3,5,7],'brute_force_small_thresholds':brute()}
if __name__=='__main__':print(json.dumps(test(),indent=2))
