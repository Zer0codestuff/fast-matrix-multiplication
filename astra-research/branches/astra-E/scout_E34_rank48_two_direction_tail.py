"""Optimize rank-48 outer-product witnesses with a 2D last-inner-index subspace."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from time import perf_counter
from sympy import Matrix
import json,sys
from verify_E33_rank48_seed_and_color_fusion import Q,parse,HERE
from audit_E20_propagation import D,seeds,NEW
from compare_E33_trace_rebate_closure import rank


def witnesses():
    A=[];B=[]
    for i,rec in enumerate(Q['multiplications'],1):
        m,P0=rec.split('=');p,q=P0.split(')*(');A.append(parse(p.strip()[1:],'a'));B.append(parse(q.strip()[:-1],'b'))
    C=[{} for _ in A]
    for i,rec in enumerate(Q['elements']):
        out,s=rec.split('=');k=i//4+1;l=i%4+1
        for m,v in parse(s,'m').items():C[int(m[1:])-1][f'c{l}{k}']=v
    return tuple([Matrix([[x.get(f'{q}{i}{j}',0) for j in range(1,5)] for i in range(1,5)]) for x in O] for O,q in zip((A,B,C),'abc'))


def RREF(A):
    I=[i for i in A if any(i)]
    if not I:return ()
    q,_=Matrix(I).rref();return tuple(tuple(x) for x in q.tolist() if any(x))


def planes(U,X):
    R=[]
    for a,b in zip(U,X):R.append((RREF(a.T.tolist()),RREF(b.tolist())))
    lines=sorted({T for X in R for T in X if len(T)==1});twos={T for X in R for T in X if len(T)==2};twos.update(RREF(a+b) for a,b in combinations(lines,2));
    for x in lines:twos.add(x)
    W={}
    for M in sorted(twos):
        bits=0;rows=Matrix(M);C=rows.nullspace()
        for i,(V1,V2) in enumerate(R):
            if any(len(L)<=len(M) and (not L or len(L)==len(M) and L==M or all(not any(Matrix(L)*x) for x in C)) for L in (V1,V2)):
                bits|=1<<i
        W.setdefault(bits,M)
    keys=sorted(W,key=lambda k:-k.bit_count());keep=[]
    for x in keys:
        if any(x&~y==0 for y,_ in keep):continue
        keep.append((x,W[x]))
    return keep,dict(generated=len(twos),distinct_masks=len(W),undominated_masks=len(keep),largest_mask=keys[0].bit_count())


def run(n):
    start=perf_counter();D.tables[NEW]=seeds(64)
    for d in range(13,64):D.put('E32-Q-closed',(2*d-6,2*d-1,2*d),rank(d)-60*d-7)
    H=[tuple(sorted([n-1]*i+[n]*(3-i))) for i in range(4)];R=D.run(n,'Q/Z',True,True,H);S=[R['result']['x'.join(map(str,h))]['rank'] for h in H];print('leaf ranks',H,S,flush=True)
    A,B,C=witnesses();P=[];W=[]
    for U,X in ((A,C),(B,A),(C,B)):
        z,q=planes(U,X);P.append(z);W.append(q);print(q,flush=True)
    r=48*S[0];best=None;n1,n2,n3=[x-y for x,y in zip(S,S[1:])];small=0
    for (a,A0),(b,B0) in product(P[0],P[1]):
        ab=a|b;c0=a&b
        for c,C0 in P[2]:
            x=(ab|c).bit_count();y=(c0|(ab&c)).bit_count();z=(c0&c).bit_count();u=48*S[0]-x*n1-y*n2-z*n3
            if u<r:r=u;best=dict(cost=r,count_by_leaf_type=[48-x,x-y,y-z,z],masks=[a,b,c],annihilators=[[list(map(str,k)) for k in p] for p in (A0,B0,C0)]);small+=1
    output=dict(square_shape=4*n-2,uncropped_shape=4*n,uncropped_rank=48*S[0],leaf_ranks=S,leaf_proofs=R['result'],axes=W,improving_candidates_seen=small,best=best,elapsed=perf_counter()-start)
    (HERE/f'E34-rank48-two-direction-tail-n{n}.json').write_text(json.dumps(output,indent=2)+'\n');print({k:v for k,v in output.items() if k!='leaf_proofs'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
