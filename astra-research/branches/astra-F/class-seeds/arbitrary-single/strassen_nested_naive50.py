#!/usr/bin/env python3
"""One naive 8-term leaf amid six independently gauged Strassen leaves."""
from strassen_nested_seed49 import *
from pathlib import Path
import subprocess
N0=[]
for i,j,k in product(range(2),repeat=3):
    q=(2*i+j,2*j+k,2*k+i)
    N0.append(tuple(tuple(int(j==p) for j in range(4)) for p in q))
verify(N0,2)
def gen(entry,l):
    Z=[]
    for i,a in enumerate(F0):
        for b in (N0 if i==l else F0):
            Z.append(tuple(kron(x,transform(y,entry['isotopies'][i],m)) for m,(x,y) in enumerate(zip(a,b))))
    assert len(Z)==50
    verify(Z,4);return Z
def main(args):
    F=json.loads((H/f'strassen_nested_seed49_{args.data_seed}.json').read_text())
    out=[]
    for i in args.ids:
      for l in args.leaves:
        Z=gen(F[i],l)
        text='16 50'+chr(10)+chr(10).join(' '.join(str(x) for x in v) for T in Z for v in T)+chr(10)
        D=H/(f'strassen_nested_naive50_{args.data_seed}_{i}_{l}_{args.steps}_{args.cap}.log')
        cmd=[str(P/'residual_integer_flip_walk.run'),str(args.steps),str(args.cap),'1','4000',str(args.walk_seed+i*11+l)]
        if not D.exists():
            partial=D.with_suffix('.partial.log')
            tm=time.monotonic()
            with partial.open('w') as f:
                Z1=subprocess.run(cmd,input=text,encoding='utf-8',stdout=f,stderr=subprocess.PIPE,check=True)
            partial.replace(D)
            print(i,l,round(time.monotonic()-tm,2),flush=True)
        vals=D.read_text().splitlines();B0=[]
        for line in vals:
            if line.startswith('verified integer rank '):
                B0=[]
                continue
            if '|' not in line:continue
            w,*T=line.split('|')
            a=int(w);T=[tuple(map(int,v.split())) for v in T]
            X=list(T);X[0]=[x*a for x in X[0]]
            B0.append(X)
        assert B0;verify(B0,4)
        print('checked',i,l,'rank',len(B0),flush=True)
        if len(B0)<50:out.append({'id':i,'leaf':l,'factors_Z':B0,'rank':len(B0)})
    (H/(f'strassen_nested_naive50_{args.data_seed}_{args.steps}_{args.cap}_{args.ids[0]}.json')).write_text(json.dumps(out,separators=(',',':'))+chr(10))
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--ids',type=int,nargs='+',default=[0,24]);p.add_argument('--leaves',type=int,nargs='+',default=[0,1,3,5])
 p.add_argument('--data-seed',type=int,default=5081);p.add_argument('--walk-seed',type=int,default=5820)
 p.add_argument('--steps',type=int,default=150000);p.add_argument('--cap',type=int,default=5)
 main(p.parse_args())
