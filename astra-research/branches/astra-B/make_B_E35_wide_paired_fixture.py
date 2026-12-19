"""Uniform wide paired 6-column mask footprint with matching long B suffix."""
from pathlib import Path
import json,sys

def run(d,raw,W):
 a=2*d;c=a+1;assert 9<=W<=c
 S={0,2,3,d,d+2,d+3};fixed={0,2,3,d-1};L={0,2*d}|set(range(1,0))|{i for i in fixed if i}|{d+i for i in fixed};g=[i for i in range(d)if i not in fixed];s=(W-9)//2
 for h in g[:s]:L.update((h,d+h))
 if len(L)<W:L.add(d+g[s])
 assert len(L)==W
 def order(X,n):return sorted(set(range(n))-X)+sorted(X)
 f=f'B-E35-WIDE-PAIRED-d{d}-W{W}';C=[i*a+j for i in range(c-W,c)for j in range(a-6,a)];B=[a*c+j for j in range(c-W,c)]
 R=dict(rank=raw-d*(W+6)-89-6*s,order_short=order(S,a),order_long=order(L,c),bound=d*(W+6)+89+6*s,theorem='uniform-wide-paired')
 P=dict(shape=[a,c,c],A_holes=[],B_holes=B,C_holes=C)
 Path(f+'-mask-certificate.json').write_text(json.dumps(P,indent=2)+'\n');Path(f+'-recipe.json').write_text(json.dumps(R,indent=2)+'\n');return f
if __name__=='__main__':print(run(*map(int,sys.argv[1:])))
