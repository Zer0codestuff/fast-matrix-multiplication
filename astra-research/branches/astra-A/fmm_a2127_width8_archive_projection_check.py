#!/usr/bin/env python3
'''Independently verify width-8 archives and search both soft flag banks.'''
from pathlib import Path
from itertools import product
from collections import Counter
import argparse,json,random,time
from fmm_a2126_width8_schema_helper import projected_archive
from fmm_a2123_668_joint_bank_rank_walk import grow
from fmm_a2122_668_flag_soft_projection import write
from fmm_a2045_KW_double_kernel_668 import opt
from fmm_a2027_KW_nonuniform_sections import tensor


def main():
    p=argparse.ArgumentParser();p.add_argument('--prefix',default='FMM-A2126-width8-lifted-binary0');p.add_argument('--max',type=int,default=80);p.add_argument('--seconds',type=int,default=75);p.add_argument('--tag',default='scan0');Q=p.parse_args();rng=random.Random(2127)
    t0=time.monotonic();P=list(Path('.').glob(Q.prefix+'-*-cr*-new*.txt'));J=[];source={};P=sorted(P,key=lambda f:-int(f.stem.split('new')[-1]));target={(6*i+j,8*j+k):1<<(8*i+k)for i,j,k in product(range(6),range(6),range(8))};T0={(6*i+j,6*j+k):1<<(6*i+k)for i,j,k in product(range(6),repeat=3)}
    for p in P:
        C,T,X,Y,E=projected_archive(p)
        assert tensor(C,6,6,8)==target and tensor([t for t in T if all(t)],6,6,6)==T0
        source[p]=[T,X,Y,E];J.append(dict(path=p.name,width=sum(all(t)for t in T),metric=E));
    print('independently verified archived parent+projection',len(P),'parent-shapes',Counter(x['metric']['bridge'] for x in J),flush=True)
    best=999;best_path=None;seen=set();G=[]
    for p in sorted(P,key=lambda p:(-source[p][-1]['bridge'],-int(p.stem.split('new')[-1])) ):
        if len(G)>=Q.max or time.monotonic()-t0>Q.seconds:break
        T,X,Y,E=source[p];k=frozenset((T[i],X[i],Y[i])for i in range(len(T)))
        if k in seen:continue
        seen.add(k)
        r,S,M=grow(T,X,Y,rng,n=12,neutral=4)
        z=dict(path=p.name,parentbridge=E['bridge'],bank=r,trace=M);G.append(z)
        if r>155:continue
        for _ in range(2):
            prev=len(S)
            for i in range(3):
                W,U=opt([list(x)for x in S],i)
                if W is not None and len(W)<len(S):S=W
            if len(S)==prev:break
        z['pair']=len(S)
        if len(S)<best:
            best=len(S);best_path=p.name
            print('best genuine map',best,z,flush=True)
            write(S,best,f'FMM-A2127-668-{Q.tag}-r{best}-verified-F2.txt')
        if best<=152:break
    print('width8 archive map finished',len(G),'best',best,flush=True)
    Path(f'FMM-A2127-668-{Q.tag}-result.json').write_text(json.dumps(dict(parent_checked=J,soft=G,best=best,best_parent=best_path),indent=2)+'\n')
if __name__=='__main__':main()
