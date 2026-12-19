#!/usr/bin/env python3
"""Resumable census in disjoint two-index shards; joins exact completed shards."""
from pathlib import Path
from collections import Counter
import glob,sys,subprocess,math,time
H=Path(__file__).resolve().parent
k=int(sys.argv[1]);lim=int(sys.argv[2]);seed=sys.argv[3]
F=H/f'seed_removal_ranks_{seed}.in'
W=H/f'deep_removals_shards_{seed}_n{k}';W.mkdir(exist_ok=True)
P0=H/f'deep_removals_{seed}_n{k}_postcodim1_masks.txt'
P1=H/f'deep_removals_{seed}_n{k}_postcodim1.log'
targets=[(i,j) for i in range(47-k+1) for j in range(i+1,47-k+2)]
C=Counter();count=0
for i,j in targets:
    R=W/f'{i:02}_{j:02}.data';S=W/f'{i:02}_{j:02}.summary'
    if not R.exists() or not S.exists():
        t=time.monotonic();u=R.with_suffix('.partial')
        with F.open() as inp,u.open('w') as fout:
            Q=subprocess.run([str(H/'deep_removals_sharded.run'),str(k),str(lim),'masks',str(i),str(j)],stdin=inp,stdout=fout,stderr=subprocess.PIPE,encoding='utf-8',check=True)
        a,b,c,word,d,e,num=Q.stderr.splitlines()[-1].split()
        assert a=='pruned' and e=='total' and int(num)==math.comb(46-j,k-2)
        u.replace(R);S.write_text(Q.stderr)
        if count%10==0 or time.monotonic()-t>2:print(i,j,'shard total',num,'deep',d,'seconds',round(time.monotonic()-t,2),flush=True)
    for l in S.read_text().splitlines():
        p=l.split()
        if p[0]=='pruned':
            C['pruned']+=int(p[1]);C['total']+=int(p[-1]);C['deep']+=int(p[4])
        else:C[tuple(map(int,p[:3]))]+=int(p[-1])
    count+=1
assert C['total']==math.comb(47,k) and C['pruned']+C['deep']==C['total']
assert sum(v for a,v in C.items() if isinstance(a,tuple))==C['deep']
with P0.open('w') as o:
    for i,j in targets:
        with (W/f'{i:02}_{j:02}.data').open() as f:
            from shutil import copyfileobj
            copyfileobj(f,o)
with P1.open('w') as o:
    for a,v in sorted((a,v) for a,v in C.items() if isinstance(a,tuple)):print(*a,v,file=o)
    print('pruned',C['pruned'],'still deep',C['deep'],'total',C['total'],file=o)
print('COMPLETE',seed,k,'shards',count,'total',C['total'],'deep',C['deep'],flush=True)
