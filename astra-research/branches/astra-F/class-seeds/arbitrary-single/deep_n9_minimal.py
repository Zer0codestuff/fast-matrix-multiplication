#!/usr/bin/env python3
"""Exhaust rank<=8 for the ten deepest AT47 eight-removal types."""
from global_pairspan_plane_rank3 import *

def go(d,m):
    X=d['terms'];r=d['rank_type'];a,b=(m+1)%3,(m+2)%3
    ra,rb,rc=r[a],r[b],r[m];assert rc in (6,7)
    D={(sum(j<<(rb*k) for k in bits(i))):(i,j) for i in range(1,1<<ra) for j in range(1,1<<rb)}
    rev={t:v for v,t in D.items()}
    T=[xor_words(rev[x[a],x[b]] for x in X if x[m]>>k&1) for k in range(rc)]
    W=system_cols(T);assert len(W)==rc
    pp=sorted(W,reverse=True)
    def syn(x):
        for k in pp:
            if x>>k&1:x^=W[k]
        return x
    G=defaultdict(list)
    for x in D:G[syn(x)].append(x)
    ZZ=tuple(G[0]);Q=sorted(q for q in G if q)
    out=set();ct=Counter()
    def check(B,k):
        for Y in combinations(B,k):
            P={};rank=0
            for i,v in enumerate(Y):
                z=1<<i
                while v:
                    j=v.bit_length()-1
                    if j not in P:P[j]=(v,z);rank+=1;break
                    q,u=P[j];v^=q;z^=u
                if not v:break
            if rank!=k:continue
            u=[0]*k
            for i,v in enumerate(T):
                z=0
                while v:
                    j=v.bit_length()-1
                    if j not in P:break
                    q,s=P[j];v^=q;z^=s
                if v:break
                for j in bits(z):u[j]^=1<<i
            else:
                if not all(u):continue
                F=[]
                for x,y in zip(Y,u):
                    t=[0]*3
                    t[a],t[b]=D[x];t[m]=y;F.append(tuple(t))
                Z=tuple(sorted(F))
                assert xor_words(rank1(*x,r) for x in Z)==xor_words(rank1(*x,r) for x in X)
                out.add(Z)
    check(ZZ,rc)
    for q in Q:check(ZZ+tuple(G[q]),rc+1)
    # Dimension-2 quotient q,r,q+r. If no bucket carries two points
    # then capacity is |ZZ|+3; choose heavier seed unless this can be 8.
    heavy=[q for q in Q if len(G[q])>=2] if len(ZZ)+3<rc+2 else Q
    checked=set()
    for q in heavy:
        for t in Q:
            if t==q:continue
            s=q^t;P=tuple(sorted((q,s,t)))
            if P in checked:continue
            B=ZZ+tuple(G[q])+tuple(G[t])+tuple(G.get(s,()))
            if len(B)<rc+2:continue
            checked.add(P);check(B,rc+2)
    if len(X)==rc+2: assert tuple(sorted(map(tuple,X))) in out
    ct.update(matrices=len(D),rank1_hull=len(ZZ),eligible_planes=len(checked),counts=Counter(len(s) for s in out))
    return {'mode':m,'counts':ct,'decompositions':sorted(out)}
if __name__=='__main__':
    A=[];C=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
    idx=set(map(int,sys.argv[1:]))
    for i,d in enumerate(C):
        if idx and i not in idx:continue
        M=max(d['rank_type'])
        m=min((j for j in range(3) if d['rank_type'][j]==M),key=lambda j:(d['rank_type'][(j+1)%3],d['rank_type'][(j+2)%3]))
        t0=time.monotonic();X=go(d,m)
        A.append({'type':i,'weight':len(d['masks']),'result':X})
        tag='_'+'_'.join(sys.argv[1:]) if idx else '_all'
        (H/('deep_n9_minimal'+tag+'.json')).write_text(json.dumps(A,separators=(',',':'))+'\n')
        print(i,len(d['masks']),m,dict(X['counts']),round(time.monotonic()-t0,2),flush=True)
