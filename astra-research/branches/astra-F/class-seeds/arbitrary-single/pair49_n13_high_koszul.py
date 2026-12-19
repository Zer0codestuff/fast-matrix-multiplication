#!/usr/bin/env python3
"""Try intrinsic Koszul certificates before the 9-dimensional Fano queue."""
from local_koszul_bounds import *

def main(args):
    n=args.radius;cut=n
    F=json.loads((H/f'pair49_deep_removals_classified_n{n}{args.class_tag}.json').read_text())
    out=H/f'pair49_n{n}_high_koszul{args.tag}.jsonl';done=set()
    if out.exists():
        for l in out.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            done.add(u['type'])
    fano=H/f'pair49_n{n}_local_fano{args.tag}.jsonl';known=set()
    if fano.exists():
        for l in fano.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            if u['status']=='complete' and not u['local']:known.add(u['type'])
    I=sorted(((i,d) for i,d in enumerate(F) if max(d['rank_type'])==n-4 and i not in known and i not in done),
            key=lambda t:(-len(t[1]['masks']),t[1]['rank_type'].count(n-4),t[0]))
    if args.top:I=I[:args.top]
    counts=Counter()
    use=H/'local_koszul_bulk.run'
    cpp=None
    if n==14 and use.exists() and not args.python:
        cpp=subprocess.Popen([str(use)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    for k,(i,d) in enumerate(I):
        t=time.monotonic();R=d['rank_type'];T=d['terms']
        if cpp:
            cpp.stdin.write(' '.join(map(str,[i,len(T),cut,*R,*[v for term in T for v in term]]))+chr(10));cpp.stdin.flush()
            j,b,m,p0,r,delta=map(int,cpp.stdout.readline().split());assert j==i
            B=(b,m,p0,r,delta)
            if k%257==0:
                x=threshold_bound(T,R,cut)
                assert (b,m,p0,delta)==tuple(x[g] for g in (0,1,2,4)) and r==min(x[3],(cut-1)*delta+1)
        else:B=threshold_bound(T,R,cut)
        v={'type':i,'shape':R,'masks':d['masks'],'bound':B,'proved_no_binary':B[0]>=cut}
        if cpp:v['bulk_ordinary_rank_cap']=True
        with out.open('a') as f:print(json.dumps(v,separators=(',',':')),file=f,flush=True)
        counts[B[0]]+=len(d['masks'])
        print(i,R,len(d['masks']),B,dict(counts),round(time.monotonic()-t,3),flush=True)
    if cpp:
        cpp.stdin.close()
        assert cpp.wait()==0

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--top',type=int,default=80);a.add_argument('--radius',type=int,default=13);a.add_argument('--class-tag',default='_unpeeled');a.add_argument('--tag',default='');a.add_argument('--python',action='store_true');main(a.parse_args())
