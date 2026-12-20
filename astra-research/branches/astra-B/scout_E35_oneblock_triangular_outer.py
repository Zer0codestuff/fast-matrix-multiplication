"""One cyclic nil off-block; exact per-outer-label embedding scans."""
from itertools import product,permutations
from functools import lru_cache
from pathlib import Path
from math import comb
from fractions import Fraction as F
import json,time,sys
from regroup_E35_band_matched import leaves,HERE
from scout_E35_three_band_outer_patterns import support,read,check,ROOT,RULES,winograd_certificate
from scout_Cstar_opposite_staggered_outer import rot

def run(cap,maxsrc=2,maxsources=24):
    L=leaves();P=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_bytes())
    db={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_bytes())['schemes']if r.get('file')}
    B={};patterns=[]
    M=[(d,m,2*d-2*m,(2*d)**3//3+0)for d in range(8,cap//2+1)for m in range(6,d-1)]
    S=[]
    for d,m,e,_ in M:
        n=2*d
        R=(n**3+9*n*n+17*n+12)//3-16*comb(m,3)+3*m*(m-1)+2*L[m,m,m]
        if R<L[n,n,n]:S.append((d,m,e,R))
    S.sort(key=lambda q:q[0])
    @lru_cache(None)
    def states(q):
        return tuple((a,b,(1<<q)-1)for a,b in product(range(1,1<<q),repeat=2))
    @lru_cache(None)
    def ok(G,q,r):
        a,b=states(q),states(r)
        P=tuple((1<<i,1<<j)for i,j in G)
        return tuple(sum(1<<j for j,y in enumerate(b)if not any(x[0]&i and y[1]&k for i,k in P))for x in a)
    def bits(x):
        while x:
            t=x&-x;x-=t;yield t.bit_length()-1
    def pool(q,T):
        Seen=set()
        for G in T:
            U=[ok(G[k],q[k],q[(k+1)%3])for k in range(3)]
            R1=[sum(1<<i for i,V in enumerate(U[2])if V>>j&1)for j in range(len(U[0]))]
            for i,V in enumerate(U[0]):
                left=R1[i]
                if not left:continue
                for j in bits(V):
                    for k in bits(left&U[1][j]):
                        key=(i,j,k)
                        if key in Seen:continue
                        Seen.add(key)
                        yield tuple(states(q[h])[u]for h,u in enumerate(key))
    winners={};near={};a0=0;ti=time.monotonic()
    for Z in P:
        f=Z['file'];q0=tuple(Z['shape'])
        if max(q0)>maxsrc or min(q0)<2:continue
        if len(patterns)>=maxsources:break
        if f in ('Strassen','Winograd'):
            O=RULES if f=='Strassen'else winograd_certificate()['outer_signs']
            X=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in O)
        else:X=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(q0,db[f]))
        try:check(X,q0)
        except AssertionError:continue
        N=support(X,q0);seen=set();ct=pos=0
        for perm in permutations(range(3)):
            q,T=rot(q0,N,perm)
            W=[tuple((sum(1<<i for i in {i for i,j in G[k]}),sum(1<<j for j in {j for i,j in G[(k-1)%3]}))for k in range(3))for G in T]
            OG=[tuple(tuple((1<<i,1<<j)for i,j in U)for U in G)for G in T]
            for P0 in pool(q,T):
                fix=[k for k,G in enumerate(OG)if not any(P0[h][0]&i and P0[(h+1)%3][1]&j for h in range(3)for i,j in G[h])]
                assert fix
                D=tuple(tuple((int(bool(a&P0[h][0])and bool(b&P0[h][0]))+int(bool(a&P0[h][1])and bool(b&P0[h][1])),int(bool(a)and bool(b)))for h,(a,b) in enumerate(V))for V in W)
                C=tuple((A.bit_count()+B.bit_count(),k)for (A,B,_),k in zip(P0,q,strict=True))
                key=C,tuple(sorted((D[k],k in fix)for k in range(len(D))))
                if key in seen:continue
                seen.add(key)
                for d,m,e,r in S:
                    dims=tuple(m*a+e*b for a,b in C)
                    if max(dims)>cap:continue
                    dd=tuple(tuple(m*a+e*b for a,b in U)for U in D)
                    old=tuple(0 if not min(V)else L[tuple(sorted(V))]for V in dd)
                    new=tuple(min(t,r)if k in fix else t for k,t in enumerate(old));ct+=1
                    o,n=sum(old),sum(new);X=tuple(sorted(dims));a=min(L[X],o)
                    if n>=o:continue
                    pos+=1
                    if X not in B or B[X]>o:B[X]=o
                    row=dict(shape=dims,outer=f,axes=perm,outer_shape=q,embedding=P0,arity=dd,old_leaf_ranks=old,new_leaf_ranks=new,old=o,new=n,broad=L[X],seed=[d,m,r],changed=[k for k in fix if old[k]>new[k]])
                    if X not in near or near[X][0]<L[X]-n:near[X]=(L[X]-n,row)
                    if n<a and (X not in winners or winners[X]['new']>n):winners[X]=row
        a0+=ct;patterns.append((f,len(seen),ct,pos));print(patterns[-1],time.monotonic()-ti,flush=True)
    opt=dict(cap=cap,tested=a0,seeds=len(S),winners=list(winners.values()),nearest=sorted(near.values(),key=lambda x:-x[0])[:35],sources=patterns,seconds=time.monotonic()-ti,scope='same outer stencil/per-slot fixed injections, broad ordinary reference; analytic seed prices must be materialized before flat witness claim')
    Path(f'B-E35-ONEBLOCK-TRIANGULAR-OUTER-cap{cap}-q{maxsrc}-{maxsources}.json').write_text(json.dumps(opt,indent=2)+'\n');print({k:v if k not in ('nearest','winners')else v[:6]for k,v in opt.items()},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
