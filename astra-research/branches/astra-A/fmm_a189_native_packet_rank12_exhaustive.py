"""Exact rank<=12 test for the native 8x8x11 local tensor over F2."""
from fmm_a188_local_koszul import *

def quotient(B,x):
    z=0
    for k,w in sorted(B.H.items(),reverse=True):
        if x>>k&1:x^=w[0]
    return x

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('fiber',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    sh,T0=data(a.native);J=json.loads(a.fiber.read_bytes())['native_anchors'];V=[tuple(bits0(v) for v in T0[i]) for i in J];D=tuple(rowrank(u[k] for u in V) for k in range(3));Q=[Coord(w[k] for w in V) for k in range(3)];T=set()
    for w in V:T.symmetric_difference_update(product(*(list(indices(q.to(v))) for q,v in zip(Q,w))))
    assert D==(8,8,11)
    W=[0]*D[2]
    for i,j,k in T:W[k]|=1<<(i*D[1]+j)
    B=Coord(W);assert len(B.B)==11
    H=defaultdict(list);atoms={}
    for u,v in product(range(1,1<<D[0]),range(1,1<<D[1])):
        m=bar(v,list(indices(u)),D[1]);q=quotient(B,m);H[q].append(m);atoms[m]=(u,v)
    W0=H[0];r0=rowrank(W0);hist=Counter();candidates=[]
    for q,R in sorted(H.items()):
        if not q:continue
        r=rowrank(W0+R);hist[r]+=1
        if r==12:
            G=Coord(W0+R);assert len(G.B)==12
            L0=[0]*len(G.B)
            for k,t in enumerate(W):
                for j in indices(G.to(t)):L0[j]|=1<<k
            assert all(L0)
            T1=set();V0=[]
            for m,k in zip(G.B,L0):
                u,v=atoms[m];T1.symmetric_difference_update(product(list(indices(u)),list(indices(v)),list(indices(k))))
                V0.append([hex(q0.from0(w)) for q0,w in zip(Q,(u,v,k))])
            assert T1==T
            candidates.append(dict(quotient=hex(q),term_bit_factors=V0,rank1_matrices=len(R)+len(W0)))
    out=dict(native_anchors=J,compact_factor_dims=D,maximum_full_rank_one_terms=len(atoms),contraction_rank=len(B.B),
        old_contraction_rank_one_count=len(W0),old_contraction_rank_one_span_rank=r0,quotient_classes=len(H)-1,
        extension_rankone_span_histogram=hist,rank12_candidates=candidates,
        exact_binary_rank=11 if r0==11 else 12 if candidates else 13,
        scope='Unrestricted binary rank of the thirteen-term native local tensor. Exhaustive all nonzero pair-factor rank-one matrices, and all one-dimensional extensions of the 11D third-axis contraction space that could be rank-one-generated. Other 301 native terms fixed only for applying this local lower bound.')
    with a.out.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
    print({k:v if not isinstance(v,list) else len(v) for k,v in out.items()},flush=True)
if __name__=='__main__':main()
