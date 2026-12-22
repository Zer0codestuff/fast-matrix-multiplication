#!/usr/bin/env python3
'''Exact one-step soft rank-one map optimization with dynamic grouping axis.'''
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
import json,random,time,argparse
from fmm_a2126_width8_schema_helper import projected_archive
from fmm_a2123_668_joint_bank_rank_walk import find_choices,reconstruct
from fmm_a2027_KW_nonuniform_sections import dyad,tensor
from fmm_a2070_KW_two_relation_balanced_rank_sieve import mat_rank
from fmm_a2122_668_flag_soft_projection import write


def grouped(T,h):
    B=defaultdict(list)
    for i,t in enumerate(T):
        if t[h]:B[t[h]].append(i)
    return B

def turn(T,X,Y,h):
    # Formula f(z) branches also at a ray zero, beyond ordinary
    # same-axis groups. For each s, sparse pairwise rank defects update
    # the exact grouped objective for that offset in an associative map.
    G=defaultdict(list);a,b=(h+1)%3,(h+2)%3;Z=(X,Y)[h-1]
    for i,t in enumerate(T):
        if not t[a]or not t[b]:continue
        G[t[h]].append((Z[i],dyad(t[a],t[b])))
    KC={0:0};best=999;ans=[]
    def r(V):
        if V not in KC:KC[V]=mat_rank(V)
        return KC[V]
    for s in range(1,64):
        M={};N={}
        for u,B in G.items():
            v=w=0
            for x,R in B:
                if (x&s).bit_count()%2:w^=R
                else:v^=R
            if v and u:M[u]=(v,r(v))
            if w:N[u]=(w,r(w))
        if not N:continue
        base=sum(t for v,t in M.values())+sum(t for v,t in N.values());benefit=Counter({u:t for u,(v,t) in N.items()});
        # z=0 evaluated if no visible discounts too.
        for u,(v,p) in M.items():
            for i,(w,q)in N.items():
                k=p+q-r(v^w)
                if k:benefit[u^i]+=k
        for z,g in benefit.items():
            val=base-g
            if not z:continue
            if val<best:best=val;ans=[]
            if val==best:ans.append((h,s,z,h))
    return best,ans

def fixed(T,X,Y,h):
    # Find update gains with A as the fixed factor in helper order; map
    # back to original axes, excluding proposed updates in fixed factor h.
    a,b=(h+1)%3,(h+2)%3;G=grouped(T,h)
    # The zero-fixed group never contributes and is removed exactly.
    if h==0:
        C,S=find_choices(T,X,Y,G);return C-(S[0][-1] if S else 0),[(a if k==0 else b,s,v,h)for k,s,v,d in S]
    T0=[[t[h],t[a],t[b]]for t in T];L=list([None,X,Y]);XX=([0]*len(T)if a==0 else L[a]);YY=([0]*len(T)if b==0 else L[b]);C,S=find_choices(T0,XX,YY,G)
    return C-(S[0][-1] if S else 0),[(a if k==0 else b,s,v,h)for k,s,v,d in S]

def move(T,X,Y,rng):
    m=999;L=[]
    G=[]
    for h in range(3):
        U=reconstruct([[t[h],t[(h+1)%3],t[(h+2)%3]]for t in T],grouped(T,h));G.append(U)
    n=min(map(len,G));h0=min(range(3),key=lambda h:len(G[h]));bestgreedy=[]
    for i in range(5):
        c,l=fixed(T,X,Y,i) if i<3 else turn(T,X,Y,i-2)
        if not l or c>n:continue
        if c<m:m=c;L=[]
        if c==m:L.extend(l)
    def rot(R,h):return [tuple(t[(i-h)%3]for i in range(3))for t in R]
    if not L:return n,None,rot(G[h0],h0)
    z=rng.choice(L);a,s,v,h=z
    T1=[t.copy()for t in T]
    for i,x in enumerate((X,Y)[a-1]):
        if (x&s).bit_count()%2:T1[i][a]^=v
    O=reconstruct([[t[h],t[(h+1)%3],t[(h+2)%3]]for t in T1],grouped(T1,h));assert len(O)==m
    return m,(T1,z,n),rot(O,h)

def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--max',type=int,default=14);p.add_argument('--tag',default='scan0');Q=p.parse_args();rng=random.Random(2140);t0=time.monotonic()
    J=json.load(open('FMM-A2128-scan1-width8-packet-escape-result.json'))['rows'];P=[];W=[]
    for d in (153,154,155,156,157):
        K=sorted([z for z in J if z['width']==d],key=lambda z:(-max(z['dims']),-z['cross'],-z['bridge']))[:4];P.extend(K)
    best=999;wn=None
    for z in P:
        if len(W)>=Q.max or time.monotonic()-t0>Q.seconds:break
        w=z['file'];C,T,X,Y,E=projected_archive(Path(w));T=[list(t)for t in T]
        for i in range(3):
            n,R,U=move(T,X,Y,rng);V=dict(source=w,step=i,width=n,move=None if R is None else R[1],before=None if R is None else R[2]);W.append(V);print(V,flush=True)
            if n<best:best=n;wn=w;write(U,n,f'FMM-A2140-{Q.tag}-r{n}-verified-F2.txt')
            if R is None or n>=R[2]:break
            T=R[0]
        if best<=152:break
    print('all-mode soft oracle best',best,'source',wn,'moves',len(W),flush=True)
    Path(f'FMM-A2140-{Q.tag}-all-group-soft-result.json').write_text(json.dumps(dict(best=best,source=wn,runs=W),indent=2)+'\n')
if __name__=='__main__':main()
