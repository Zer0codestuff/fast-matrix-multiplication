#!/usr/bin/env python3
'''Exact lower-bound attempts on actual new open packet residuals via compressed Koszul.'''
from pathlib import Path
from itertools import product
import argparse,json,math,random,time
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
from fmm_a2018_KW25_binary_full_shell import tensor,wedge

def olmap(t,M):
 z=0
 for i in inds(t):z^=M[i]
 return z

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q=p.parse_args();u=time.monotonic();rng=random.Random(2145)
 J=json.load(open('FMM-A2143-open-subtotal-compact-jobs.json'))['jobs'];seen=set();O=[]
 for U in J:
    S=tuple(U['active']);
    if S in seen:continue
    seen.add(S);T=U['terms'];D=U['shape'];r=U['target_rank'];C=[];w=None;best=(0,1)
    opts=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        for k in range(3,min(10,D[h])+1):
            for i in range(1,k-1):
                b0=math.comb(k-1,i);d0=min(math.comb(k,i)*D[a],math.comb(k,i+1)*D[b]);
                if d0>b0*(r-1):opts.append((h,k,i,b0,d0))
    opts.sort(key=lambda t:(t[1],t[4]));rounds=0
    for k0 in range(12):
        if w or time.monotonic()-u>Q.seconds:break
        for h,k,i,b0,d0 in opts:
            if w or time.monotonic()-u>Q.seconds:break
            M=[rng.randrange(1<<k)for i0 in range(D[h])];
            if rank(M)!=k:continue
            B=[t.copy()for t in T]
            for t in B:t[h]=olmap(t[h],M)
            d=D.copy();d[h]=k;W=tensor(B);v=wedge(W,d,h,i);rounds+=1
            if v*best[1]>best[0]*b0:
                best=(v,b0);C.append(dict(hold=h,k=k,p=i,rank=v,scale=b0,map=M));
                print('best',r,D,v,b0,'ratio',v/b0,C[-1],flush=True)
            if v>b0*(r-1):w=C[-1];assert w['rank']==v
    O.append(dict(active=S,old=r,dim=D,attempts=rounds,proof=w,records=C))
 print('proved',[(z['old'],bool(z['proof']))for z in O],flush=True)
 Path(f'FMM-A2145-{Q.tag}-open-subtotal-Koszul-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
