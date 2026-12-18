"""All two-product leakage directions outside the compact dominant-factor quotient span."""
from fmm_a185_dominant_affine_dp import *

def tprod(w,D):
    a,b,c=w;return bar(bar(c,list(indices(b)),D[2]),list(indices(a)),D[1]*D[2])

def spaces(t,D):
    r=[];m=(1<<(D[1]*D[2]))-1;rows=[(t>>(i*D[1]*D[2]))&m for i in range(D[0])]
    def smod(L):
        H={}
        for w in L:
            while w:
                h=w.bit_length()-1
                if h not in H:H[h]=w;break
                w^=H[h]
            if len(H)>2:return None
        R=[sum(((w>>j)&1)<<i for i,w in enumerate(L)) for j in H]
        if len(R)==2:R.append(R[0]^R[1])
        return R
    r0=smod(rows)
    if r0 is None:return None
    V=[0]*D[1];W=[0]*D[2]
    for i in indices(t):
        a,i0=divmod(i,D[1]*D[2]);b,c=divmod(i0,D[2]);V[b]|=1<<(a*D[2]+c);W[c]|=1<<(a*D[1]+b)
    r1=smod(V);r2=smod(W)
    if r1 is None or r2 is None:return None
    return r0,r1,r2


def init(matroid,satura):
    Z=json.loads(matroid.read_bytes());T=Z['column_directions'];S=json.loads(satura.read_bytes());H=max(S['results'],key=lambda p:p['anchor']);I=H['packet_directions'];assert H['complete'];
    orig=[tuple(bits0(v) for v in T[i]) for i in I];base=set(orig);fresh=set(tuple(int(v,16) for v in t) for t in H['fresh_bit_factors']);all0=base|fresh
    F0=Counter((k,v) for w in all0 for k,v in enumerate(w));(axis,x0),its=max(F0.items(),key=lambda z:z[1]);order=[axis,*[k for k in range(3) if k!=axis]];Q=[Coord(v[k] for v in orig) for k in order];D=[len(q.B) for q in Q];u0=Q[0].to(x0);u0i=list(indices(u0));b1,b2=D[1]*D[2],D[2];shift=u0i[0]*b1;mask=(1<<b1)-1
    S=[]
    def rep(v):
        u,v,w=[q.to(v[k]) for q,k in zip(Q,order)]
        t=tprod((u,v,w),D);z=(t>>shift)&mask;return t^bar(z,u0i,b1),z
    for w in sorted(all0):
        if w[axis]==x0:continue
        q,m=rep(w);assert q;S.append((q,m,w))
    P={}
    for q,m,w in S:
        u=list(w)
        if (Q[0].to(w[axis])>>u0i[0])&1:u[axis]^=x0
        z=tuple(u);assert rep(z)==(q,0)
        P[q]=z
    return D,Q,rep,S,P,base,axis,x0,order,u0


def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('matroid',type=Path);p.add_argument('saturation',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    D,Q,rep,S,P,base,axis,x0,order,u0=init(a.matroid,a.saturation)
    C=Coord(q for q,m,w in S);B=[0];
    for q in C.B:B += [r^q for r in B]
    assert len(B)==1<<17
    H=Counter();L=[]
    for j,t in enumerate(B[1:],1):
        r=spaces(t,D)
        if r is None:continue
        ranks=tuple((len(q)+1)//2 for q in r);H[ranks]+=1
        if max(ranks)<2:continue
        atoms={tprod(v,D):v for v in product(*r)}
        R=[];K=[]
        for q,w in atoms.items():
            v=t^q
            if v<=q or v not in atoms:continue
            hin=not C.rem(q)[0];kin=not C.rem(v)[0];assert hin==kin
            if hin:K.append((w,atoms[v]))
            else:R.append((w,atoms[v]))
        if not R:continue
        # All listed projected pairs are exact and need two leakage directions; no unlisted pair can leave the compact factor spans.
        for v,w in R:assert tprod(v,D)^tprod(w,D)==t and C.rem(tprod(v,D))[0] and C.rem(tprod(w,D))[0]
        L.append(dict(sum_q_coordinate=j,sum_q_hex=hex(t),ranks=ranks,leaking_pairs=R,internal_pairs=K))
    with a.out.open('x') as q:json.dump(dict(source=str(a.saturation),dimension=len(C.B),basis=list(map(hex,C.B)),factor_dims=D,
        tested_nonzero=len(B)-1,low_flatten_stats=[[list(k),v] for k,v in sorted(H.items())],rank2_sums_with_leaking_pairs=len(L),
        leaking_total=sum(len(s['leaking_pairs']) for s in L),results=L,
        scope='Complete: both quotients outside the 17D subspace, sum in it, sum of tensor rank two. Tensor rank one and zero sums are reducible at no extra term cost after allowing an unrestricted dominant matrix fiber.'),q,indent=2);q.write('\n')
    print(dict(rank2_sums=len(L),pairs=sum(len(s['leaking_pairs']) for s in L),low_flatten_stats=H),flush=True)
if __name__=='__main__':main()
