#!/usr/bin/env python3
"""Necessary mod4 condition for every concise local replacement, any rank."""
from global_pairspan_plane_rank3 import *
import argparse

def basis2(src):
    K=list(system_cols(src).values());r=len(K)
    for i in range(16):
        if len(system_cols(K+[1<<i]))>len(K):K.append(1<<i)
    assert len(K)==16
    P={};U=[]
    for i,k in enumerate(K):
        v=1<<i
        while k:
            b=k.bit_length()-1
            if b not in P:P[b]=(k,v);break
            x,y=P[b];k^=x;v^=y
        assert k
    for i in range(16):
        x=1<<i;v=0
        while x:
            k=x.bit_length()-1;y,z=P[k];x^=y;v^=z
        U.append(v)
    return r,U
def apply(U,x):
    return xor_words(U[j] for j in bits(x))
def dyad_apply(rhs,UU):
    SS=65535;M=(1<<256)-1
    A=[(rhs>>(256*i))&M for i in range(16)]
    r0=[xor_words(A[j] for j in range(16) if UU[0][j]>>i&1) for i in range(16)]
    out=0
    for i,row in enumerate(r0):
        L=[(row>>(16*i))&SS for i in range(16)]
        for j in range(16):
            mid=xor_words(L[k] for k in range(16) if UU[1][k]>>j&1)
            out|=apply(UU[2],mid)<<(16*(16*i+j))
    return out
def one(S,R,J,extras):
    J=set(bits(J));rr=[];UU=[]
    for m in range(3):
        r,U=basis2([S[i][m] for i in J]+extras.get(m,[]))
        rr.append(r);UU.append(U)
    mask=sum(1<<((i*16+j)*16+k) for i,j,k in product(range(16),repeat=3)
             if (i>=rr[0])+(j>=rr[1])+(k>=rr[2])>=2)
    T=dyad_apply(R,UU)&mask
    def cols():
        for i,t in enumerate(S):
            if i in J:continue
            u=[apply(U,x) for U,x in zip(UU,t)]
            for m in range(3):
                y=u[m]
                for k in range(16):
                    u[m]=1<<k;yield rank1(*u,shape)&mask
                u[m]=y
    E=system_cols(cols())
    return member(E,T),len(E),mask.bit_count()

def orbits(J,name):
    verified=H/'n9_seed_stabilizers.json'
    if name!='AT47' and verified.exists():
        perm=json.loads(verified.read_text())[name]['unique_permutations']
    else:
        Fs=json.loads((H/'global_pairframe_switch_isotopies.json').read_text())
        perm=[v[4:47+4] for r in Fs['frames'][name]['orientations'].values()
              for v in r['maps'] if v[4:][47]==47]
    assert len(perm)==len(set(map(tuple,perm))) and all(sorted(p)==list(range(47)) for p in perm)
    remain=set(J);out=[]
    for j in sorted(J):
        if j not in remain:continue
        L=list(bits(j));O={sum(1<<p[k] for k in L) for p in perm}
        assert j in O and remain>=O
        out.append((j,tuple(sorted(O))));remain-=O
    assert not remain
    return out,perm
def main(args):
    F=(H/args.file);V=F.read_text().splitlines();J=[int(l.split()[0]) for l in V]
    if args.sample:J=Random(args.seed).sample(J,min(args.sample,len(J)))
    if args.isotopes:
        assert not args.sample
        W,perm=orbits(J,args.name)
        print('isotopy representatives',len(W),'seeds',len(perm),flush=True)
    else:W=[(j,(j,)) for j in J]
    S=read(args.name);R=residual(S,shape,goal);t0=time.monotonic();ct=Counter();out=[]
    filename=F.stem+f'_local_outer_mod4_{args.sample}_{args.seed}'+('_isotopes' if args.isotopes else '')
    cp=H/(filename+'.journal.jsonl');done={}
    if cp.exists():
        for l in cp.read_text().splitlines():
            try:x=json.loads(l)
            except json.JSONDecodeError:continue
            done[x[0]]=x[1]
    with cp.open('a') as f:
        for j,(k,orb) in enumerate(W):
            if k in done:r=done[k]
            else:
                r,s,d=one(S,R,k,{})
                print(json.dumps((k,r),separators=(',',':')),file=f,flush=True)
            ct['lifts' if r else 'blocked']+=len(orb)
            if r:out.extend(orb)
            if j%100==99:print(j+1,dict(ct),round(time.monotonic()-t0,1),flush=True)
    (H/(filename+'.json')).write_text(json.dumps({'counts':ct,'not_blocked':out},separators=(',',':'))+chr(10))
    print(len(J),dict(ct),'sec',round(time.monotonic()-t0,1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file');p.add_argument('--name',default='AT47');p.add_argument('--sample',type=int,default=0);p.add_argument('--seed',type=int,default=201)
    p.add_argument('--isotopes',action='store_true')
    main(p.parse_args())
