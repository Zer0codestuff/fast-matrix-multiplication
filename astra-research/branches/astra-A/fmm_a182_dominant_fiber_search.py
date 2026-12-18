"""Binary local rank improvement via the free matrix rank of one dominant packet fiber."""
from fmm_a181_segre_saturation_binary import *
from itertools import combinations

def rankmat(t,a,b):return rowrank((t>>(i*b))&((1<<b)-1) for i in range(a))
def matrix_split(t,a,b):
    V=[(t>>(i*b))&((1<<b)-1) for i in range(a)];C=Coord(V);R=[0]*len(C.B)
    for i,w in enumerate(V):
        for k in indices(C.to(w)):R[k]|=1<<i
    assert len(R)==rankmat(t,a,b) and all(R)
    return list(zip(R,C.B))

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('matroid',type=Path);p.add_argument('saturation',type=Path);p.add_argument('out',type=Path);p.add_argument('--outside',type=int,default=6);p.add_argument('--seconds',type=int,default=40);a=p.parse_args();dline=time.monotonic()+a.seconds
    Z=json.loads(a.matroid.read_bytes());T=Z['column_directions'];S=json.loads(a.saturation.read_bytes());H=max(S['results'],key=lambda p:p['anchor']);I=H['packet_directions'];assert H['complete'];
    orig=[tuple(bits0(v) for v in T[i]) for i in I];base=set(orig);fresh=set(tuple(int(v,16) for v in t) for t in H['fresh_bit_factors']);all0=base|fresh
    sh,W=srcdata(a.native);full=[tuple(bits0(v) for v in w) for w in W];A=[i for i,w in enumerate(full) if w in base];assert len(A)==H['anchor']
    F0=Counter((k,v) for w in all0 for k,v in enumerate(w));(axis,x0),its=max(F0.items(),key=lambda z:z[1]);order=[axis,*[k for k in range(3) if k!=axis]];Q=[Coord(v[k] for v in orig) for k in order];D=[len(q.B) for q in Q];u0=Q[0].to(x0);u0i=list(indices(u0));b1,b2=D[1]*D[2],D[2];shift=u0i[0]*b1;mask=(1<<b1)-1
    S=[]
    def rep(v):
        u,v,w=[q.to(v[k]) for q,k in zip(Q,order)]
        t=bar(bar(w,list(indices(v)),b2),list(indices(u)),b1)
        z=(t>>shift)&mask;return t^bar(z,u0i,b1),z
    X,Y=0,0
    for i in A:
        q,m=rep(full[i]);X^=q;Y^=m
    for w in sorted(all0):
        if w[axis]==x0:continue
        q,m=rep(w);assert q;S.append((q,m,w))
    print(dict(axis=axis,dominant_bits=hex(x0),dominant_atoms=its,outside_atoms=len(S),anchor_outside=sum(full[i][axis]!=x0 for i in A),quotient_dimension=rowrank(q for q,m,w in S)),flush=True)
    left=a.outside//2;right=a.outside-left;G=defaultdict(list);counts=Counter();complete=True
    def ways(j):
        for ids in combinations(range(len(S)),j):
            c=0;q=0;m=0
            for i in ids:c|=1<<i;q^=S[i][0];m^=S[i][1]
            yield c,q,m
    for j in range(left+1):
        for c,q,m in ways(j):G[q].append((c,m,j))
        if time.monotonic()>dline:complete=False;break
    hits=Counter();best=1000;selected={};valid=0
    if complete:
        for j in range(right+1):
            for k,(c,q,m) in enumerate(ways(j)):
                if k%8192==0 and time.monotonic()>dline:complete=False;break
                for b,s,f in G.get(q^X,[]):
                    if (b&c) or (f==j and b>c) or j<f:continue
                    w=b|c;M=Y^m^s;r=rankmat(M,D[1],D[2]);score=f+j+r
                    hits[f+j,r]+=1
                    if score<best:best=score;selected={}
                    if score==best and len(selected)<30:selected[w]=M
            if not complete:break
    def verify(Z,M):
        W0=[S[i][2] for i in indices(Z)]
        for v,w in matrix_split(M,D[1],D[2]):
            t=[0,0,0];t[axis]=x0;t[order[1]]=Q[1].from0(v);t[order[2]]=Q[2].from0(w);W0.append(tuple(t))
        T0=set()
        for i in A:T0.symmetric_difference_update(j for j,c in sp((W[i],1),sh) if c.denominator==1 and int(c)%2)
        # Direct full-coordinate product expansion, independent of compact quotient/slice arithmetic.
        for v in W0:
            x,y,z=map(list,map(indices,v));u,v0,w=[sh[j]*sh[(j+1)%3] for j in range(3)]
            T0.symmetric_difference_update((i*v0+j)*w+k for i,j,k in product(x,y,z))
        assert not T0 and len(W0)==best
        return dict(outside_atoms=[list(map(hex,S[i][2])) for i in indices(Z)],matrix_rank=rankmat(M,D[1],D[2]),all_atoms=[list(map(hex,t)) for t in W0])
    cand=[verify(z,m) for z,m in selected.items()]
    with a.out.open('x') as q:json.dump(dict(source=str(a.saturation),axis=axis,dominant_bits=hex(x0),dominant_atoms=its,outside_atoms=len(S),selected_native_anchor=A,complete=complete,
        tested_outside_cap=a.outside,quotient_dimension=rowrank(q for q,m,w in S),absolute_best=best,best_candidates=cand,
        quotient_hits=[(i,j,n) for (i,j),n in sorted(hits.items())],scope='Rank-one factors outside the dominant fiber are from complete packet Segre saturation; the residual matrix may use arbitrary rank-one products of that one dominant factor, including products outside the packet.'),q,indent=2);q.write('\n')
    print(dict(complete=complete,hits=sum(hits.values()),best=best,candidates=len(cand)),flush=True)
if __name__=='__main__':main()
