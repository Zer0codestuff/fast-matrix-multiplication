#!/usr/bin/env python3
"""Exact D1069 per-slot pricing on staggered companion-invariant strips."""
from compare import *
from adaptive_control import pareto
def side(t,a,v):
    # The a-th vertex is row index of leg a and col of leg a-1.
    x=tuple(sorted({i//4 for i,(_,L) in enumerate(t[a])if L}))
    y=tuple(sorted({i%4 for i,(_,L) in enumerate(t[(a-1)%3])if L}))
    assert x and y
    return x,y
def strips(q):
    if q==2:return (2,)
    if q==3:return (3,)
    if q==4:return (2,2)
    if q==5:return (2,3)
    raise NotImplementedError
def effective(q,a):
    ss=strips(q);items=[sum(z for i,z in enumerate(ss)if b>>i&1)for b in range(1<<len(ss))]
    width={}
    J=[side(t,a,q)for t in S0]
    for v in itertools.product(range(1,1<<len(ss)),repeat=4):
        x=sum(items[q]for q in v)
        ee=[];bits=[]
        for U,V in J:
            u=v[U[0]]
            for j in U[1:]:u|=v[j]
            w=v[V[0]]
            for j in V[1:]:w|=v[j]
            ee.append(items[u&w]);bits.append(u&w)
        width.setdefault(x,[]).append((tuple(ee),v,tuple(bits)))
    for n,raw in width.items():
        # Keep distinct numeric width profiles for exact pricing. A concrete
        # representative stores the actual strip intersections for replay.
        d={}
        for w,v,g in raw:d.setdefault(w,(v,g))
        W=np.array(list(d),dtype=np.int16)
        ix=np.arange(len(W))
        Z,W0=pareto(W,ix)
        width[n]=(Z,[d[tuple(W[j])]for j in W0])
    return width
def bestprices(C,old):
    local=np.zeros((6,6,6),dtype=np.int32)
    for k in itertools.product(range(1,6),repeat=3):local[k]=C[tuple(sorted(k))]
    out={};rows=0
    M={(a,q):effective(q,a)for a in range(3)for q in range(2,6)}
    for t in itertools.product(range(2,6),repeat=3):
        for a,b,c in itertools.product(*[M[i,k].items()for i,k in enumerate(t)]):
            n=(a[0],b[0],c[0]);k=tuple(sorted(n))
            A,B,D=a[1][0],b[1][0],c[1][0]
            vals=local[A[:,None,None,:],B[None,:,None,:],D[None,None,:,:]].sum(axis=-1)
            rows+=len(A)*len(B)*len(D)
            i,j,h=np.unravel_index(vals.argmin(),vals.shape)
            q=int(vals[i,j,h])
            if q>=out.get(k,dict(rank=10**9))['rank']:continue
            entries=[u[1][1][v]for u,v in zip((a,b,c),(i,j,h))]
            wh=np.stack([A[i],B[j],D[h]],axis=1)
            memo=dict(shape=n,rank=q,nominal=t,masks=[v for v,g in entries],leaf_masks=[g for v,g in entries],
                      leaf_histogram=[(k,w)for k,w in sorted(__import__('collections').Counter(map(tuple,wh.tolist())).items())],
                      ordinary_integral_prior=C[k],known_equal_axis_D1069=old.get(k))
            out[k]=memo
            if q<C[k] and (old.get(k)is None or q<old[k]):print('STRIP',memo,flush=True)
    return out,rows
def main():
    data=load();C,K=prior(20,data,[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'observed'),((12,16,16),1824,'observed')])
    L=leaves(data,5,1)
    old={tuple(k*4 for k in s):48*len(v[0][1][0])for s,v in L.items()if v}
    out,rows=bestprices(C,old)
    f=HERE/'staggered-invariant-strips-cap20.json'
    f.write_text(json.dumps(dict(rows=rows,prior_source_sha=sh(CAT),output=[[k,v]for k,v in sorted(out.items())]),separators=(',',':'))+'\n')
    print(f,sh(f),rows,flush=True)
if __name__=='__main__':main()
