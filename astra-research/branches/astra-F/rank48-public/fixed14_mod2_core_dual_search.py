#!/usr/bin/env python3
"""Exhaustive binary rank-16 extension with 14 projected rank-one pairs fixed; their C factors are free."""
from pathlib import Path
from collections import Counter
import itertools,json,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from lift_core import *
from find_rank3_completion import system,solve
from mod8_family_obstruction import kernel

def masks(f):return sum((a&1)<<j for j,a in enumerate(f))
def prodmat(a,b,d):return sum(b<<(d*i) for i in bits(a))
def tables(V):return [[xor_words(V[j][w] for j in bits(u)) for u in range(len(V[0]))] for w in range(1<<len(V))]
def expand(cols,n=6):
    T=[[0]*256 for _ in range(1<<n)]
    for i,c in enumerate(cols):
        for j in range(8): T[1<<i][1<<j]=c[j]
    for b in range(1,1<<n):
        l=b&-b
        for c in range(1,256):
            if b==l and c==c&-c:continue
            if b!=l:T[b][c]=T[l][c]^T[b^l][c]
            else:r=c&-c;T[b][c]=T[b][r]^T[b][c^r]
    return T
def qmul(coeffs,a,b):
    return xor_words(coeffs[i] for i in bits(a&b))
def main(name):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());R=[r&1 for r in D0['residual']]
    D1=json.loads((D/(name+'_core_boundary.json')).read_text());C=[tuple(masks(f) for f in r) for r in D1['core_terms']]
    A,B,W=[list(f) for f in zip(*C)]
    P=[prodmat(a,b,6) for a,b in zip(A,B)]
    Q=BinaryQuotient.build(P,36,0);linP=system(P);assert len(linP)==14
    targetsA=[sum((R[64*a+8*(b+2)+c]&1)<<(8*b+c) for b in range(6) for c in range(8)) for a in range(2)]
    targetsB=[sum((R[64*(a+2)+8*b+c]&1)<<(8*a+c) for a in range(6) for c in range(8)) for b in range(2)]
    targetsAB=[[sum((R[64*a+8*b+c]&1)<<c for c in range(8)) for b in range(2)] for a in range(2)]
    QAs=BinaryQuotient.build((prodmat(b,c,8) for b,c in zip(B,W)),48,0);QBs=BinaryQuotient.build((prodmat(a,c,8) for a,c in zip(A,W)),48,0)
    TA=list(map(QAs.project,targetsA));TB=list(map(QBs.project,targetsB))
    la=system(TA);lb=system(TB);assert len(la)==len(lb)==2
    mul=[expand([[X.project(1<<(8*i+j)) for j in range(8)] for i in range(6)]) for X in (QAs,QBs)]
    stats=Counter();solutions=[]
    h={}
    for a,b in itertools.product(range(1,64),repeat=2):
        ab=prodmat(a,b,6);h.setdefault(Q.project(ab),[]).append((a,b,ab))
    assert {q[2] for q in h[0]}==set(P)
    def full(a,b,w):
        cs0=[prodmat(bi,wi,8) for bi,wi in zip(b,w)];p0=system(cs0)
        x=[solve(p0,t) for t in targetsA]
        cs1=[prodmat(ai,wi,8) for ai,wi in zip(a,w)];p1=system(cs1)
        y=[solve(p1,t) for t in targetsB]
        if None in x or None in y:return
        stats['cross_exact_pending_top']+=1
        K0=kernel(cs0);K1=kernel(cs1)
        for u,v in itertools.product(range(1<<len(K0)),repeat=2):
            X=[x[0]^xor_words(K0[t] for t in bits(u)),x[1]^xor_words(K0[t] for t in bits(v))]
            # For each B-top column solve its two remaining output rows simultaneously.
            f=[qmul(w,k,X[0])|(qmul(w,k,X[1])<<8) for k in K1];L=system(f)
            out=[]
            for j in range(2):
                U=targetsAB[0][j]^qmul(w,X[0],y[j]);V=targetsAB[1][j]^qmul(w,X[1],y[j])
                t=solve(L,U|(V<<8))
                if t is None:break
                out.append(y[j]^xor_words(K1[k] for k in bits(t)))
            if len(out)==2:
                Y=out
                ans=[(a[i]*4+sum((x0>>i&1)<<j for j,x0 in enumerate(X)),b[i]*4+sum((y0>>i&1)<<j for j,y0 in enumerate(Y)),w[i]) for i in range(len(w))]
                t=xor_words(rank1(*x,(8,8,8)) for x in ans);assert t==sum(v<<j for j,v in enumerate(R))
                solutions.append(ans);return
    # Quotient-zero extras: each must contribute in both boundaries (each boundary rank requirement is 2).
    # If its projected matrix is rank-one in the fixed span, it repeats a native pair exactly.
    q0=[]
    for i,(a,b,_) in enumerate(C):
        for c in range(1,256):
            ga=mul[0][b][c];gb=mul[1][a][c]
            if ga and gb and solve(la,ga) is not None and solve(lb,gb) is not None:q0.append((i,c,ga,gb))
    stats['zero_quotient_single_candidates']=len(q0)
    for (i,c,ga,gb),(j,d,ha,hb) in itertools.combinations(q0,2):
        if ga==ha or gb==hb:continue
        ww=W.copy();ww[i]^=c;ww[j]^=d;stats['zero_quotient_cross_candidates']+=1
        full(A+[A[i],A[j]],B+[B[i],B[j]],ww+[c,d])
        if solutions:break
    print(name,'zero case',dict(stats),flush=True)
    # Quotient-nonzero extras must have equal image and common c in F2.
    for q,Pairs in sorted(h.items()):
        if not q or solutions:continue
        for (a,b,ab),(g,k,gk) in itertools.combinations(Pairs,2):
            d=solve(linP,ab^gk);assert d is not None
            XA=list(system([B[i] for i in bits(d)]+[b,k]).keys())
            AA=list(system([B[i] for i in bits(d)]+[b,k]).values())
            BB=list(system([A[i] for i in bits(d)]+[a,g]).values())
            if min(len(AA),len(BB))<2:continue
            stats['nonzero_quotient_rankone_pair_candidates']+=1
            for c in range(1,256):
                t=system(mul[0][v0][c] for v0,idx in AA)
                if any(solve(t,t0) is None for t0 in TA):continue
                t=system(mul[1][v0][c] for v0,idx in BB)
                if any(solve(t,t0) is None for t0 in TB):continue
                stats['nonzero_quotient_cross_candidates']+=1
                ww=[wi^(c if d>>i&1 else 0) for i,wi in enumerate(W)]
                full(A+[a,g],B+[b,k],ww+[c,c])
                if solutions:break
            if solutions:break
    stats['exact_binary_solutions_found']=len(solutions)
    print(name,'complete' if not solutions else 'positive',dict(stats),flush=True)
    out={'scheme':name,'scope':'14 specified A-bottom and B-bottom pairs, C free, 2 arbitrary additional products; expression in F2','searched_exhaustively_unless_witness':not solutions,'counters':stats,'witness_masks':solutions}
    (D/(name+'_fixed14_core_binary_search.json')).write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    for name in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical']:main(name)
