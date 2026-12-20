"""Finite paired-label layouts for the cyclic two-flag VWW physical leaves."""
from functools import lru_cache
from itertools import product,permutations
from pathlib import Path
from fractions import Fraction as F
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
from scout_E35_three_band_outer_patterns import support,read,check,ROOT,RULES,winograd_certificate
from scout_Cstar_opposite_staggered_outer import rot

def run(cap,maxsrc,limit=8000):
    R=leaves();P0=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_bytes())
    db={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_bytes())['schemes']if r.get('file')}
    B={(0,2),(2,1),(0,0),(1,1),(0,1)}
    @lru_cache(None)
    def states(q):
        return tuple((F0,F1,F2,(1<<q)-1)for F0,F1,F2 in product(range(1,1<<q),repeat=3))
    @lru_cache(None)
    def ok(K,a,b):
        W=list(states(b));D=[]
        j0=tuple(sum(1<<j for i,j in K if i==k)for k in range(a))
        for U in states(a):
            p=[]
            for F,T in B:
                q=0
                for i in range(a):
                    if U[F]>>i&1:q|=j0[i]
                p.append((T,q))
            D.append(sum(1<<j for j,V in enumerate(W)if all(not (V[T]&q)for T,q in p)))
        return tuple(D)
    def iterate(C):
        while C:
            h=C&-C;C^=h;yield h.bit_length()-1
    def pool(q,T):
        Seen=set()
        for G in T:
            U=[ok(G[k],q[k],q[(k+1)%3])for k in range(3)]
            R1=[sum(1<<i for i,V in enumerate(U[2])if V>>j&1)for j in range(len(U[0]))]
            for i,V in enumerate(U[0]):
                left=R1[i]
                if not left:continue
                for j in iterate(V):
                    for k in iterate(left&U[1][j]):
                        key=(i,j,k)
                        if key in Seen:continue
                        Seen.add(key)
                        yield tuple(states(q[h])[u]for h,u in enumerate(key))
    def signature(P,G):
        return tuple(frozenset((a,b)for i,j in G[k]for a,b in product(range(4),repeat=2)if P[k][a]>>i&1 and P[(k+1)%3][b]>>j&1)for k in range(3))
    ss=[]
    for p in HERE.glob('*_Q_B-E35-OPPOSITE-BIFLAG-VWW-NONLOCAL-*-fullguard*-certificate.json'):
        J=json.loads(p.read_bytes());n=J['shape'][0];m,l=len(J['V']),len(J['W']);
        if not J.get('overlap'):continue
        assert J['new_rank']<=R[n,n,n]
        ss.append(dict(d=n//2,m=m,l=l,weights=(m,m,2*l,n-2*(m+l)),rank=J['new_rank'],archive=p.name))
    print('seeds',ss,flush=True)
    byshape={};close={};total=0;hits=0;sec=time.monotonic();sources=[]
    for W in P0:
        q0=tuple(W['shape']);f=W['file']
        if max(q0)>maxsrc or min(q0)<2:continue
        if f in ('Strassen','Winograd'):
            O=RULES if f=='Strassen'else winograd_certificate()['outer_signs']
            X=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in O)
        else:X=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(q0,db[f]))
        try:check(X,q0)
        except AssertionError:continue
        T0=support(X,q0);seen=set();ct=hit=0
        for perm in permutations(range(3)):
            if max(q0)>2 and len(seen)>=limit:break
            q,T=rot(q0,T0,perm)
            for P in pool(q,T):
                if max(q)>2 and len(seen)>=limit:break
                Z=tuple(signature(P,G)for G in T);Y=tuple(tuple(sorted(F))for F in P);key=q,Z,Y
                if key in seen:continue
                seen.add(key)
                fix=[k for k,G in enumerate(Z)if all(not (F&B)for F in G)]
                assert fix
                masks=[tuple({i for i,j in G[k]} & {j for i,j in G[k-1]}for k in range(3))for G in Z]
                for J in ss:
                    W0=J['weights'];S=tuple(sum(v*h.bit_count()for v,h in zip(W0,X,strict=True))for X in P)
                    if max(S)>cap:continue
                    Us=[tuple(sum(W0[i]for i in v)for v in W1)for W1 in masks];old=[0 if not min(D)else R[tuple(sorted(D))]for D in Us];new=[min(r,J['rank'])if k in fix else r for k,r in enumerate(old)]
                    o,n=sum(old),sum(new);ct+=1;hit+=int(n<o)
                    X=tuple(sorted(S));obs=byshape.setdefault(X,[R[X],R[X],None]);obs[0]=min(obs[0],o)
                    if n<o:
                        W1=dict(shape=S,formula=J,source=f,outer_axes=perm,outer_shape=q,embedding=P,macro_shapes=Us,old_leaves=old,new_leaves=new,chosen=[i for i in fix if new[i]<old[i]])
                        g=R[X]-n
                        if X not in close or close[X][0]<g:close[X]=(g,n,W1)
                        if n<obs[1]:
                            obs[1]=n;obs[2]=W1
        if ct:
            hits+=hit;total+=ct;sources.append((f,len(seen),ct,hit));print(sources[-1],time.monotonic()-sec,flush=True)
    wins=sorted([dict(rank=n,old=o,sorted_shape=X,gain=o-n,**W)for X,(o,n,W)in byshape.items()if W and n<o],key=lambda q:-q['gain'])
    J=dict(cap=cap,q3_sample_limit=limit,tested=total,same_stencil_gains=hits,strict=len(wins),wins=wins,sources=sources,seeds=ss,closest=sorted(close.values(),key=lambda z:-z[0])[:50],seconds=time.monotonic()-sec,scope='shared fixed maximal coordinate embeddings with VWW colour flags; competitor pinned broad ordinary ranks; simple mask upper on eligible leaves; physical full replay still needed')
    Path(f'B-E35-OPPOSITE-BIFLAG-OVERLAP-STAGGERED-OUTER-cap{cap}-q{maxsrc}.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('wins','sources','closest')else v[:8]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96,int(sys.argv[2])if len(sys.argv)>2 else 2)
