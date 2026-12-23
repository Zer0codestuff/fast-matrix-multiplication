"""Exact determinant routing and edge-group cost fixtures, standard library only."""
import json
from itertools import product
from functools import lru_cache
from random import Random

rng=Random(8927341)

def determinant(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A]
    n=len(A)
    out=1
    for j in range(n):
        pos=next((k for k in range(j,n) if A[k][j]),None)
        if pos is None:return 0
        if pos!=j:A[j],A[pos]=A[pos],A[j];out=-out
        pivot=A[j][j];out=out*pivot%p
        inv=pow(pivot,-1,p)
        for k in range(j+1,n):
            q=A[k][j]*inv%p
            for b in range(j+1,n):A[k][b]=(A[k][b]-q*A[j][b])%p
            A[k][j]=0
    return out%p

def rank(A,p):
    if not A or not A[0]:return 0
    A=[list(map(lambda x:x%p,r)) for r in A]
    row=0
    for j in range(len(A[0])):
        pos=next((k for k in range(row,len(A)) if A[k][j]),None)
        if pos is None:continue
        A[row],A[pos]=A[pos],A[row]
        inv=pow(A[row][j],-1,p)
        for k in range(row+1,len(A)):
            q=A[k][j]*inv%p
            for b in range(j+1,len(A[0])):A[k][b]=(A[k][b]-q*A[row][b])%p
            A[k][j]=0
        row+=1
        if row==len(A):break
    return row

def cols(A,subset):
    return [[row[c] for c in subset] for row in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def graph_cost(edges, ids):
    return len({edges[i][0] for i in ids})+len({edges[i][1] for i in ids})

def best_partition_cost(edges, cap):
    n=len(edges); size=1<<n
    vals={mask:graph_cost(edges,[i for i in range(n) if mask>>i&1])
          for mask in range(1,size) if mask.bit_count()<=cap}
    @lru_cache(None)
    def opt(mask):
        if not mask:return 0
        first=mask&-mask
        best=2*n
        sub=mask
        while sub:
            if sub&first and sub in vals:
                best=min(best,vals[sub]+opt(mask^sub))
            sub=(sub-1)&mask
        return best
    return opt(size-1)

def assign(D,p):
    e=len(D);n=len(D[0])
    A=eye(n)
    chosen=[]
    for c in range(n):
        for j in range(e):
            B=[row[:] for row in A]
            for i in range(n):B[i][c]=D[j][i][c]
            if determinant(B,p):
                chosen.append(j);A=B;break
        else:raise AssertionError("no nonzero determinant extension")
    assert determinant(A,p)!=0
    return chosen

def make_lane(p,n,epoch_count):
    D=[[[0]*n for _ in range(n)] for _ in range(epoch_count)]
    support=[set() for _ in D]
    occ=0
    for c in range(n):
        # A representative may occur arbitrarily often, including cancellation.
        for _ in range(rng.randrange(1,8)):
            j=rng.randrange(epoch_count)
            v=[rng.randrange(p) for _ in range(n)]
            support[j].add(c);occ+=1
            for i,w in enumerate(v):D[j][i][c]=(D[j][i][c]+w)%p
        j=rng.randrange(epoch_count)
        support[j].add(c);occ+=1
        for i in range(n):
            D[j][i][c]=(D[j][i][c]+int(i==c)-sum(A[i][c] for A in D))%p
    assert all(sum(A[i][c] for A in D)%p==int(i==c)
               for i,c in product(range(n),repeat=2))
    assert all(all(not any(A[i][c] for i in range(n)) or c in visited
                   for c in range(n)) for A,visited in zip(D,support))
    return D,support,occ

def main():
    cases=0; lanes=0; epochs=0; occurrences=0; chosen=0
    exhaustive_terms=0; graphs=0; indep_checks=0; strict_multi_epoch=0
    for p in (2,3,5,7):
        for n in range(1,10):
            for _ in range(6):
                edges=sorted(rng.sample(list(product(range(4),repeat=2)),n))
                e=rng.randrange(2,7)
                ell=rng.randrange(1,4)
                graphs+=1;cases+=1
                L=[make_lane(p,n,e) for j in range(ell)]
                # Set a cache sufficient for BOTH actual algebraic boundary envelopes.
                m=max(1,max((rank(A,p)+1)//2 for D,S,o in L for A in D),
                      max((sum(graph_cost(edges,S[j]) for D,S,o in L)+1)//2
                          for j in range(e)))
                g=best_partition_cost(edges,m)
                sum_cost=0
                for D,S,o in L:
                    assignment=assign(D,p)
                    if len(set(assignment))>1:strict_multi_epoch+=1
                    if n<=3:
                        val=0
                        for f in product(range(e),repeat=n):
                            A=[[D[f[c]][i][c] for c in range(n)] for i in range(n)]
                            val+=determinant(A,p);exhaustive_terms+=1
                        assert val%p==1
                    groups=[]
                    for j in range(e):
                        J=[c for c,v in enumerate(assignment) if v==j]
                        assert set(J)<=S[j]
                        assert rank(cols(D[j],J),p)==len(J)
                        assert len(J)<=2*m; indep_checks+=1
                        for start in range(0,len(J),m):
                            h=J[start:start+m]
                            assert graph_cost(edges,h)<=graph_cost(edges,S[j])
                            groups.append(h)
                    assert sorted(c for H in groups for c in H)==list(range(n))
                    charge=sum(graph_cost(edges,H) for H in groups)
                    assert g<=charge<=2*sum(graph_cost(edges,H) for H in S)
                    sum_cost+=charge;lanes+=1;epochs+=e;occurrences+=o;chosen+=n
                assert ell*g<=sum_cost<=4*m*e
    return dict(graph_fixtures=graphs,fields=[2,3,5,7],lanes=lanes,epoch_matrices=epochs,
                occurrence_contributions=occurrences,assigned_columns=chosen,
                independent_epoch_checks=indep_checks,
                exhaustive_determinant_terms=exhaustive_terms,
                multi_epoch_routings=strict_multi_epoch)

if __name__=="__main__":
    print(json.dumps(main(),indent=2))

