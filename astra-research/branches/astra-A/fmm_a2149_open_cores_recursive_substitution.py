#!/usr/bin/env python3
'''Exact rank-one physical slice peeling + bounded compressed Koszul leaves.'''
from pathlib import Path
from itertools import product
import argparse,json,math,random,time
from fmm_a2018_KW25_binary_full_shell import tensor,compact,test,rank1_slices,cut,wedge
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-states',type=int,default=1800);p.add_argument('--tag',default='scan0');Q=p.parse_args();start=time.monotonic();rng=random.Random(2149)

def leaf(W,d,r,M):
    if max(d)>=r:return ['slice',max(d)]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        for k in (3,4,5,6,7):
            if k>d[h]:break
            for p in (1,2,3):
                if p>=k:break
                z=math.comb(k-1,p);x=min(math.comb(k,p)*d[a],math.comb(k,p+1)*d[b]);
                if x<=z*(r-1):continue
                for _ in range(M):
                    X=[rng.randrange(1<<k)for i in range(d[h])]
                    if rank(X)<k:continue
                    V=set()
                    for t in W:V.symmetric_difference_update(tuple(t[j]if j!=h else w for j in range(3))for w in inds(X[t[h]]))
                    w=list(d);w[h]=k;v=wedge(V,w,h,p)
                    if v>z*(r-1):return ['Koszul',h,k,p,X,v,z]


def verify_peel(W,d,r):
    seen={};cnt=0;deep=0;reason='exhausted branch budget (not exact rank search)'
    def run(W,d,r,path):
        nonlocal cnt,deep
        if time.monotonic()-start>Q.seconds or cnt>=Q.max_states:return None
        if max(d)>=r:return path+[['flattening',d,r]]
        L=(frozenset(W),d,r)
        if L in seen:return None
        seen[L]=True;cnt+=1;deep=max(deep,len(path))
        a=leaf(W,d,r,1 if len(path)<3 else 0)
        if a:return path+[a]
        if len(path)>10:return None
        V=[];attempt=set()
        for h in range(3):
            for i,u,v in rank1_slices(W,d,h):
                for j,w in [((h+1)%3,u),((h+2)%3,v)]:
                    k=(j,w)
                    if k in attempt:continue
                    attempt.add(k)
                    Z,e=cut(W,j,w);U=(frozenset(Z),e,r-1)
                    if U in seen:continue
                    p=(max(e),sum(e),-len(Z));V.append((p,Z,e,[h,i,j,w]))
        V.sort(key=lambda t:t[0],reverse=True)
        for _,Z,e,c in V[:12]:
            A=run(Z,e,r-1,path+[[r,d,'literal rank-one slice quotient',c]])
            if A:return A
        return None
    a=run(W,d,r,[]);return a,cnt,deep


def main():
    O=[];J=json.load(open('FMM-A2146-open-direct-components-jobs.json'))
    for G in J:
        T=G['terms'];r=G['n'];d=tuple(G['d']);W=tensor(T);H,n,k=verify_peel(W,d,r);z=dict(old=r,d=d,proof=H,nodes=n,depth=k);O.append(z);print(z,flush=True)
    Path(f'FMM-A2149-{Q.tag}-substitution-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
