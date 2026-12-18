#!/usr/bin/env python3
"""All 36 minimal outer-basis choices, exact min rank profiles for remaining native slices."""
from residual_release4_rank20_pencil_sat import prepare,D
from residual_structure import rank,xor_words
from find_rank3_completion import system,solve
from collections import Counter
import itertools,json,sys
def mix(A,x):return xor_words(A[i] for i in range(len(A)) if x>>i&1)
def trans2(A):return [sum(((A[j]>>i)&1)<<j for j in range(2)) for i in range(2)]
def inv2(A):
    S=system(A)
    return [solve(S,1<<i) for i in range(2)]
def main(name):
    R,E,B,ds,Q,G=prepare(name);a,b,c=ds
    N=R['residual']
    slices0=[[sum((N[64*i+8*j+k]&1)<<j for j in range(8)) for i in range(8)] for k in range(8)]
    slices=[[sum(Q[b*c*i+c*j+k]<<j for j in range(b)) for i in range(a)] for k in range(8)]
    all2=[u for u in itertools.permutations((1,2,3),2) if rank(u)==2];assert len(all2)==6
    def outer(u,v):return [v if u>>i&1 else 0 for i in range(a)]
    def add(L,U):return [x^y for x,y in zip(L,U)]
    def ext(G,L):
        A,B,C=zip(*G);Q=trans2(inv2(L))
        return [outer(mix(A,l),mix(B,q)) for l,q in zip(L,Q)]
    def masks(A):
        Z=[[0]*len(A[0])]
        for u in A:Z+=[add(v,u) for v in Z]
        return Z
    S0=[rank([xor_words(slices0[k][i] for k in range(8) if u>>k&1) for i in range(8)]) for u in range(256)]
    S1=masks(slices)
    Q0=[[] for i in range(6)]
    for i,L in enumerate(all2):Q0[i]=ext(G[0],L)
    C=Counter();out=[]
    for i,j in itertools.product(range(6),repeat=2):
        Z=masks(Q0[i]+ext(G[1],all2[j]))
        p=[min(rank(add(v,u)) for u in Z) for v in S1]
        lower=sum(x<y for x,y in zip(p,S0));higher=sum(x>y for x,y in zip(p,S0));q=(lower,higher);C[q]+=1
        out.append({'basis_choices':[all2[i],all2[j]],'rank_lower_n_slices':lower,'rank_higher_n_slices':higher,
            'lower_detail':[(u,x,y) for u,(x,y) in enumerate(zip(p,S0)) if x<y],'pattern':p})
    print('all exact 36 profile comparisons (#lower,#higher):',dict(C),flush=True)
    (D/(name+'_release4_rank20_pencil_min_rank_profiles.json')).write_text(json.dumps({'released':E,'profiles':out},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
