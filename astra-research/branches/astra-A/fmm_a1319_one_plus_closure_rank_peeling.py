"""Rank-peel all one-plus closure tensors using two independent margins and certified small direct sums."""
from pathlib import Path
import itertools as it,collections as co,gzip,json
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
def free_terms(S,I):
    R=[];P=[]
    for h in range(3):
        q,K=dependencies([S[i][h]for i in I])
        P.append({I[j]for Z in K for j in Z})
    for i in I:
        D=[h for h in range(3)if i not in P[h]]
        if len(D)>=2:R.append((i,D))
    return R
def marginal_disjoint(S,B,C):
    for h in range(3):
        P=pivots(S[i][h]for i in C)
        V=pivots(S[i][h]for i in B)
        Y=pivots(residue(X,P)for X in V.values())
        if len(Y)!=len(V):return False
    return True
def close(S,groups):
    K=[set(I)for I in groups];log=[]
    while True:
        J=sorted(set().union(*K)) if K else []
        if not J:break
        T=free_terms(S,J)
        if T:
            i,h=T[0];log.append(('term',i,h))
            for U in K:U.discard(i)
            K=[U for U in K if U];continue
        A=None
        for B in K:
            C=set(J)-B
            if marginal_disjoint(S,B,C):
                A=B;break
        if A is None:break
        # Original packet minimality implies any of its subpackets retain their original cardinality.
        assert len(A)<=4;log.append(('direct',sorted(A)))
        K.remove(A)
    return log,[sorted(A)for A in K]
def main():
    H=json.loads(Path('FMM-A1317-plus-one-packet-growth-envelope-result.json').read_text())
    S=m.evaluation(m.A['base']);P=H['packet'];R=[];C=co.Counter()
    for I,U in H['larger']:
        V=[P[i]for i in I];A,B=close(S,V)
        n=sum(map(len,V));b=sum(map(len,B));C[(n,b)]+=1
        R.append(dict(indices=I,terms=n,peel=A,remaining=B))
        if B:print('remaining',n,b,B,flush=True)
    print('histogram',dict(C),flush=True)
    with Path('FMM-A1319-one-plus-closure-rank-peeling-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
