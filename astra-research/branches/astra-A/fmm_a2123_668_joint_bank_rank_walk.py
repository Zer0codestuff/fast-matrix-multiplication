#!/usr/bin/env python3
'''Exact best rank-one change in either soft flag map, optimizing A-bank ranks.'''
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
import argparse,json,random,time
from fmm_a1984_KauersWood_667_restriction import data
from fmm_a2045_KW_double_kernel_668 import maps,enc,opt
from fmm_a2122_668_flag_soft_projection import tether,write,restore,search
from fmm_a2070_KW_two_relation_balanced_rank_sieve import factor
from fmm_a2027_KW_nonuniform_sections import dyad,tensor


def vsum(v):
    out=[0]
    for x in v:out.extend(y^x for y in out[:])
    return out

def combset(v):
    R=vsum(v);assert len(set(R))==len(R);return {x:i for i,x in enumerate(R)}

def find_choices(terms,X,Y,G):
    BU={};cost=0
    for a,I in G.items():
        M=0
        for i in I:
            _,b,c=terms[i]
            M^=dyad(b,c)
        V=factor(M);cost+=len(V);L=[]
        for h,U in enumerate((X,Y)):
            o=2-h
            Q=[0]*6
            for i in I:
                x=U[i];v=terms[i][o]
                while x:
                    j=x&-x;x^=j;Q[j.bit_length()-1]^=v
            L.append((combset([x[h]for x in V]),combset([x[1-h]for x in V]),vsum(Q)))
        BU[a]=L
    best=0;ans=[]
    for h in range(2):
        for s in range(1,64):
            add=Counter();pen=Counter();costup=0
            for a,L in BU.items():
                C,R,T=L[h];V=T[s]
                if V==0:continue
                if V not in R:
                    costup+=1
                    for u in C:
                        if u:pen[u]+=1
                else:
                    m=R[V]
                    for u,k in C.items():
                        if (m&k).bit_count()%2:add[u]+=1
            for z,c in add.items():
                gain=c-costup+pen[z]
                if gain>best:best=gain;ans=[]
                if gain==best:ans.append((h,s,z,gain))
    return cost,ans


def reconstruct(T,G):
    R=[]
    for a,I in G.items():
        M=0
        for i in I:M^=dyad(T[i][1],T[i][2])
        R.extend([a,b,c]for b,c in factor(M))
    return R


def grow(T,X,Y,rng,n=18,neutral=3):
    T=[list(x)for x in T];G=defaultdict(list)
    for i,(a,b,c) in enumerate(T):G[a].append(i)
    hist=[];seen=set();best=None;bs=999;bh=None
    for step in range(n):
        score,ans=find_choices(T,X,Y,G)
        if best is None or score<bs:
            C=reconstruct(T,G);assert len(C)==score;best=C;bs=score;bh=hist.copy()
        seen.add(hash(tuple(map(tuple,T))));rng.shuffle(ans);choose=None
        if not ans or (ans[0][-1]==0 and neutral==0):break
        if ans[0][-1]==0:neutral-=1
        for a,s,z,d in ans:
            h=a+1;I=[i for i,x in enumerate((X,Y)[a])if (s&x).bit_count()%2]
            for i in I:T[i][h]^=z
            sig=hash(tuple(map(tuple,T)))
            if sig not in seen:choose=(a,s,z,d);break
            for i in I:T[i][h]^=z
        if not choose:break
        hist.append(choose)
    return bs,best,bh

def main():
    p=argparse.ArgumentParser();p.add_argument('--charts',type=int,default=80);p.add_argument('--seconds',type=int,default=120);p.add_argument('--tag',default='scan0');Q=p.parse_args();N=Q.charts;deadline=time.monotonic()+Q.seconds
    src='FMM-A2045-Lille-6x6x8-LRP.bz2';F,orient,sha=data(src,(6,6,8));assert len(F)==203
    F=[(enc(a),[enc(b[8*i:8*(i+1)])for i in range(6)],[enc(c[8*i:8*(i+1)])for i in range(6)]) for a,b,c in F]
    J=json.load(open('FMM-A2045-668-double-binary-projection-frontier-result.json'));K=[];rng=random.Random(2123);best=999;bestopt=999
    for ch,z in enumerate(J['charts'][:N]):
        if time.monotonic()>=deadline:break
        for h,a,T,X,Y in tether(F,z['U'],z['V']):
            for do in (0,1):
                before=[]
                if do:
                    raw,T0,before=search(T,X,Y,rng,greedy=10,loose=1)
                else:T0=T
                r,W,trace=grow(T0,X,Y,rng)
                base=dict(chart=ch,flag=[h,a],mode=do,bankrank=r,raw_trace=before,bank_trace=trace);K.append(base)
                if r<best:
                    best=r;print('A-bank',r,base,flush=True);write(W,r,f'FMM-A2123-668-{Q.tag}-bank{r}-F2.txt')
                if r>min(best+3,166):continue
                for _ in range(2):
                    before=len(W)
                    for j in range(3):
                        V,S=opt([list(x)for x in W],j)
                        if V is not None and len(V)<len(W):W=V
                    if len(W)==before:break
                base['paired']=len(W)
                if len(W)<bestopt:
                    bestopt=len(W);print('after paired compression',bestopt,base,flush=True);write(W,bestopt,f'FMM-A2123-668-{Q.tag}-opt{bestopt}-F2.txt')
    print('finished',len(K),'best bank',best,'best full',bestopt,flush=True)
    with Path(f'FMM-A2123-668-{Q.tag}-joint-bank-result.json').open('x')as file:json.dump(dict(source=src,sha=sha,charts=N,verify=K,best_bank=best,best_compressed=bestopt),file,indent=2)
if __name__=='__main__':main()
