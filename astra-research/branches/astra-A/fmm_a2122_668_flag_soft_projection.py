#!/usr/bin/env python3
'''Constructive simultaneous two-soft-bank binary 668 restrictions (A2121).'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import json,random,time,argparse
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a2045_KW_double_kernel_668 import maps,enc,opt
from fmm_a2027_KW_nonuniform_sections import tensor,dyad,nullspace,components

MASK=[[i for i in range(64)if (i&s).bit_count()%2]for s in range(64)]

def row(x,K):return sum(((x&w).bit_count()%2)<<j for j,w in enumerate(K))

def mat(V,K):return sum(row(V[i],K)<<(len(K)*i)for i in range(6))

def pack(x):return sorted({x[0],x[1],x[0]^x[1]})

def tether(F,U,V):
    L,E=maps(U,V)
    H=[(A,mat(B,L),mat(C,E)) for A,B,C in F]
    for h,a in product(pack(U),pack(V)):
        if (h&a).bit_count()%2:continue
        X=[mat(B,[a])for A,B,C in F];Y=[mat(C,[h])for A,B,C in F]
        yield h,a,H,X,Y


def restore(terms):return [list(f)for f in terms if all(f)]

def count(T):return sum(bool(b and c)for a,b,c in T)

def write(T,r,path):
    assert tensor(T,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
    with Path(path).open('x')as file:
        file.write('6 6 6 '+str(r)+'\n')
        for a,b,W in T:
            w=sum((W>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
            file.write(f'{a} {b} {w}\n')

def search(T,X,Y,rng,greedy=10,loose=3):
    # ΔX = s⊗z; kth residual bank row changes iff s·x_k=1,
    # and precisely labels z change to zero. Counts are *conditioned*
    # on the opposite bank being live, so no double counting.
    a0,b0,c0=map(list,zip(*T));by=[]
    for U in (X,Y):by.append([[i for i,x in enumerate(U)if (x&s).bit_count()%2]for s in range(64)])
    width=count(T);best=width;book=(b0.copy(),c0.copy(),[]);trace=[];seen=set()
    for step in range(greedy):
        sig=hash((tuple(b0),tuple(c0)));seen.add(sig);pool=[];prio=-1000
        for h,(a,b) in enumerate(((b0,c0),(c0,b0))):
            for s in range(1,64):
                k0=by[h][s];z=Counter(a[i]for i in k0 if b[i]);cost=z.pop(0,0)
                if not z:continue
                for v,cn in z.most_common(3):
                    p=cn-cost
                    if p<prio:break
                    if p>prio:prio=p;pool=[]
                    pool.append((h,s,v,p))
        if not pool or prio<0:break
        if prio==0:
            if not loose:break
            loose-=1
        rng.shuffle(pool);chosen=None
        for h,s,v,p in pool:
            a=(b0,c0)[h]
            for i in by[h][s]:a[i]^=v
            sig=hash((tuple(b0),tuple(c0)))
            if sig not in seen:chosen=(h,s,v,p);break
            for i in by[h][s]:a[i]^=v
        if chosen is None:break
        trace.append(chosen);width-=chosen[-1];assert width==sum(bool(b and c)for b,c in zip(b0,c0))
        if width<best:best=width;book=(b0.copy(),c0.copy(),trace.copy())
    return best,list(zip(a0,book[0],book[1])),book[2]

def main():
    p=argparse.ArgumentParser();p.add_argument('--charts',type=int,default=100);p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q=p.parse_args();N=Q.charts;deadline=time.monotonic()+Q.seconds
    src='FMM-A2045-Lille-6x6x8-LRP.bz2';F,orient,sha=data(src,(6,6,8));assert len(F)==203
    F=[(enc(a),[enc(b[8*i:8*(i+1)])for i in range(6)],[enc(c[8*i:8*(i+1)])for i in range(6)]) for a,b,c in F]
    J=json.load(open('FMM-A2045-668-double-binary-projection-frontier-result.json'));K=[];rng=random.Random(2122);best=999;bestopt=999
    for ch,z in enumerate(J['charts'][:N]):
        if time.monotonic()>=deadline:break
        for h,a,T,X,Y in tether(F,z['U'],z['V']):
            raw,U,L=search(T,X,Y,rng)
            if raw>min(best+3,174):continue
            H=restore(U);assert len(H)==raw
            assert tensor(H,6,6,6)=={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
            base=dict(chart=ch,flag=[h,a],raw=raw,trace=L);K.append(base)
            if raw<best:
                best=raw;print('raw',raw,base,flush=True);write(H,raw,f'FMM-A2122-668-{Q.tag}-soft-raw{raw}-F2.txt')
            for _ in range(2):
                before=len(H)
                for j in range(3):
                    W,S=opt([list(x)for x in H],j)
                    if W is not None and len(W)<len(H):H=W
                if len(H)==before:break
            base['paired']=len(H)
            if len(H)<bestopt:
                bestopt=len(H);print('after paired compression',bestopt,base,flush=True);write(H,bestopt,f'FMM-A2122-668-{Q.tag}-soft-opt{bestopt}-F2.txt')
    print('verified',len(K),'best raw',best,'best compressed',bestopt,flush=True)
    with Path(f'FMM-A2122-668-{Q.tag}-soft-projection-result.json').open('x')as file:json.dump(dict(source=src,sha=sha,charts=N,verify=K,best_raw=best,best_compressed=bestopt),file,indent=2)
if __name__=='__main__':main()
