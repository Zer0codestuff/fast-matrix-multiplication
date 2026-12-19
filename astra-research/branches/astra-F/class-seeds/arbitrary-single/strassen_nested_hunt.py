#!/usr/bin/env python3
"""Rank-drop hunt from exact nested Strassen seeds with independent local gauges."""
from strassen_nested_seed49 import *
import re

def run(args):
    F=json.loads((H/f'strassen_nested_seed49_{args.data_seed}.json').read_text())
    out=[]
    for i in args.ids:
        t=F[i]
        text='16 49'+chr(10)+chr(10).join(' '.join(str(x) for x in v) for T in t['factors_Z'] for v in T)+chr(10)
        D=H/(f'strassen_nested_hunt_{args.data_seed}_{i}_{args.steps}_{args.cap}.log')
        cmd=[str(P/'residual_integer_flip_walk.run'),str(args.steps),str(args.cap),'2','3000',str(args.walk_seed+i)]
        if not D.exists():
            partial=D.with_suffix('.partial.log')
            tm=time.monotonic()
            with partial.open('w') as f:
                Z=subprocess.run(cmd,input=text,encoding='utf-8',stdout=f,stderr=subprocess.PIPE,check=True)
            partial.replace(D)
            print(i,round(time.monotonic()-tm,2),flush=True)
        vals=D.read_text().splitlines();B0=[]
        for l in vals:
            if l.startswith('verified integer rank '):
                B0=[]
                continue
            if '|' not in l:continue
            w,*T=l.split('|')
            a=int(w);T=[tuple(map(int,v.split())) for v in T]
            X=list(T);X[0]=[x*a for x in X[0]]
            B0.append(X)
        if not B0:print('no output',i,vals[:1],flush=True);continue
        # The last checkpoint, whether 48 or 49, is checked exactly against
        # the full 4x4 tensor, not just against the walker input.
        verify(B0,4)
        print('checked',i,'rank',len(B0),flush=True)
        if len(B0)<49:out.append({'id':i,'factors_Z':B0,'rank':len(B0)})
    (H/(f'strassen_nested_hunt_{args.data_seed}_{args.steps}_{args.cap}_{args.ids[0]}.json')).write_text(json.dumps(out,separators=(',',':'))+chr(10))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--ids',type=int,nargs='+',default=[0,5,20,60])
    p.add_argument('--data-seed',type=int,default=5081);p.add_argument('--walk-seed',type=int,default=5820)
    p.add_argument('--steps',type=int,default=100000);p.add_argument('--cap',type=int,default=5)
    run(p.parse_args())
