#!/usr/bin/env python3
"""Rank16 search: freeze a dual octad from a known rank17 light slice; eliminate diagonal tails."""
from residual_sat import *
from prepare_fano_coverage import get,D
from residual_binary_rank_lift import evaluate as ev,make_terms
from residual_rank17_population_lift import decode
from pathlib import Path
import itertools,random,time,math,hashlib
def mix(A,x):return xor_words(A[i] for i in bits(x))
def tr(T,X,ell):
    active=[(a,b) for a,b,c in X if (ell&c).bit_count()%2]
    assert len(active)==8
    A,B=[list(a) for a in zip(*active)]
    A0,B0=system(A),system(B);assert len(A0)==len(B0)==8
    C=[ell]+[1<<i for i in range(8) if i!=next(bits(ell))]
    Cm=mat_trans(C);C0=system(Cm);assert len(C0)==8
    R=[[solve(A0,1<<i) for i in range(8)],[solve(B0,1<<i) for i in range(8)],Cm]
    Q=[0]*512
    for i,j,k in itertools.product(range(8),repeat=3):
        if T[64*i+8*j+k]:
            for a,b,c in itertools.product(*(list(bits(R[m][z])) for m,z in enumerate((i,j,k)))):
                Q[64*a+8*b+c]^=1
    assert all(Q[64*i+8*j]==int(i==j) for i,j in itertools.product(range(8),repeat=2))
    return Q,lambda t:(mix(A,t[0]),mix(B,t[1]),solve(C0,t[2]))
def bb(Q,rows,cols):
    Ds=[tuple(sum(Q[64*i+8*j+k]<<v for v,j in enumerate(cols)) for i in rows) for k in range(1,8)]
    return [rank([xor_words(Ds[j][i] for j in bits(x)) for i in range(len(rows))]) for x in range(1,128)]
def cut_ranks(Q,fast=False):
    R=[0]*127
    # Fixed entries on 4-by-4 disjoint row/column masks.
    for s in itertools.combinations(range(8),4):
        t=[i for i in range(8) if i not in s]
        for j,rk in enumerate(bb(Q,s,t)):R[j]=max(rk,R[j])
    # Exact minimum across all 256 diagonal completions of each slice.
    if not fast:
        S=slices(Q,2)[1:]
        for x in range(1,128):
            M=choose_comb(S,x)
            base=[v&~(1<<i) for i,v in enumerate(M)]
            z=8
            for y in range(256):
                r=rank([a^(1<<i if y>>i&1 else 0) for i,a in enumerate(base)])
                if r<z:z=r
                if z==R[x-1]:break
            assert z>=R[x-1];R[x-1]=z
    return R
def cnf(Q,R):
    C=CNF();X=[[[C.new() for j in range(8)] for m in range(2)]+[[False]+[C.new() for j in range(7)]] for i in range(8)]
    Cs=[[] for i in range(512)]
    for A,B,H in X:
        D=[[C.AND(a,b) for b in B] for a in A]
        for i,j,k in itertools.product(range(8),range(8),range(1,8)):
            if i!=j:Cs[64*i+8*j+k].append(C.AND(D[i][j],H[k]))
    for i,j,k in itertools.product(range(8),range(8),range(1,8)):
        if i!=j:C.assert_parity(Cs[64*i+8*j+k],Q[64*i+8*j+k])
    for n,r in enumerate(R,1):
        if r<3:continue
        L=[]
        for _,_,f in X:
            a=False
            for j in bits(n):a=C.XOR(a,f[j+1])
            L.append(a)
        C.add(C.tally(L,r))
    for i in range(7):
        a,b=X[i][0],X[i+1][0];eq=True
        for u,v in reversed(list(zip(a,b))):
            C.add(C.NEG(eq),C.NEG(u),v);eq=C.AND(eq,C.NEG(C.XOR(u,v)))
    return C,X
def main(name,path,tries,budget):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    S=get(name,2)['invertible_slices'];N=decode(path)
    N=[t for t in N if len(t[1])==17]
    rng=random.Random(82621);rng.shuffle(N);keys=set();tries0=[]
    for tag,X in N:
        choices=[q for q in S if sum((c&q).bit_count()%2 for a,b,c in X)==8]
        rng.shuffle(choices)
        for ell in choices[:2]:
            T,undo=tr(Q,X,ell)
            B=bytes(T[64*i+8*j+k] for i,j,k in itertools.product(range(8),range(8),range(1,8)) if i!=j)
            if B in keys:continue
            keys.add(B);tries0.append((tag,ell,T,undo))
        if len(tries0)>=tries:break
    print('light bases to test',len(tries0),'sampled cells',len(N),flush=True)
    for k,(tag,ell,T,undo) in enumerate(tries0):
        R=cut_ranks(T);C,X=cnf(T,R);t=time.monotonic();S=Cadical195(bootstrap_with=C.clauses,with_proof=True)
        S.conf_budget(budget);v=S.solve_limited();stats=S.accum_stats()
        print('trial',k,ell,'min-rank hist',dict(Counter(R)),'sat',v,'conflicts',stats['conflicts'],'sec',round(time.monotonic()-t,3),flush=True)
        if v is not True:continue
        M=set(i for i in S.get_model() if i>0);V={i:i in M for i in range(1,C.n+1)}
        U=[tuple(sum(C.val(v,V)<<i for i,v in enumerate(f)) for f in t) for t in X]
        W=ev(make_terms(U));A0=[(1<<i,1<<i,sum((T[72*i+k]^W[72*i+k]%2)<<k for k in range(8))) for i in range(8)]
        F=[undo(u) for u in U+A0]
        assert [x%2 for x in ev(make_terms(F))]==Q
        print('VERIFIED rank16 with frozen light basis',F,flush=True)
        (D/(name+'_residual_rank16_binary_verified_frozen_basis.json')).write_text(json.dumps({'rank':16,'masks':F,'light_mask':ell,'seed':tag},separators=(',',':'))+'\n')
        return
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
