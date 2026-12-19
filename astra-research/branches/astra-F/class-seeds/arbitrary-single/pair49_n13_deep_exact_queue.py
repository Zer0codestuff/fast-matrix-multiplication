#!/usr/bin/env python3
"""Prioritize the strongest finite candidate direction reductions for exact CP SAT."""
from pair49_n13_deep_exact_sat import *
import argparse

def main(args):
    F=H/args.bounds;P0=H/args.peeling;count=0;attempted=set()
    while True:
        D=json.loads(F.read_text())['types'];B=set()
        if P0.exists():
            for l in P0.read_text().splitlines():
                try:x=json.loads(l)
                except json.JSONDecodeError:continue
                if x['closed']:B.update(x['masks'])
        done=set()
        for f in H.glob(f'pair49_n{args.radius}_deep_exact_*.json'):
            try:u=json.loads(f.read_text())
            except json.JSONDecodeError:continue
            if u.get('result') is not None:done.add(tuple(sorted(u['old_masks'])))
        choices=[]
        for j,d in enumerate(D):
            i=d.get('type',j);Q=tuple(sorted(d['masks']));q=d['certificate']
            if set(Q)<=B or Q in done or Q in attempted or d['proved_no_binary'] or q['lower']!=args.rank:continue
            cnt={m:n for m,n,distinct,_ in q['substitution'] if distinct}
            v=math.prod(cnt.get(m,1<<s) for m,s in enumerate(d['rank_type']))
            choices.append((v,-len(d['masks']),i,d))
        if not choices:
            if not args.follow or len(D)>=args.expected:return
            time.sleep(8);continue
        v,_,i,d=min(choices)
        print('begin',i,len(d['masks']),v,flush=True)
        args.strong=True
        ans=run(d,i,args);count+=1;attempted.add(tuple(sorted(d['masks'])))
        if ans['result'] is True:
            print('BINARY MODEL SHOULD BE TRANSFERRED',i,ans['old_masks'],flush=True)
            return
        if count>=args.limit:return
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--bounds',default='pair49_n13_deep_prepass_lineonly.json')
    a.add_argument('--radius',type=int,default=13);a.add_argument('--rank',type=int,default=12);a.add_argument('--expected',type=int,default=236)
    a.add_argument('--peeling',default='pair49_n13_deep_eligible_peeling_lineonly.jsonl')
    a.add_argument('--tag',default='_linequeue');a.add_argument('--seconds',type=int,default=200)
    a.add_argument('--limit',type=int,default=24);a.add_argument('--follow',action='store_true')
    main(a.parse_args())
