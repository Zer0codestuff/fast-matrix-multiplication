"""Detect exact ordinary duplicate pairs in independently verified schemes."""
from collections import defaultdict,Counter
from hashlib import blake2b
from math import gcd
from pathlib import Path
import gzip,json,sys
HERE=Path(__file__).resolve().parent


def run(paths,name="duplicate-pairs-scout.json"):
    z={}
    for p in paths:
        out=[];matches=[defaultdict(list) for _ in range(3)]
        with gzip.open(p,'rt') as s:
            h,*shape,r=s.readline().split();r=int(r);assert h=='FMMQ1'
            for i,L in enumerate(s):
                k=list(map(int,L.split()));j=2;H=[];F=[];sg=[]
                for f in range(3):
                    n=k[j];v=k[j+1:j+1+2*n];j+=1+2*n
                    g=gcd(*v[1::2]);c=g if v[1]>0 else -g;sg.append(c)
                    u=tuple(v if c==1 else [t if h%2==0 else t//c for h,t in enumerate(v)]);F.append(u)
                    H.append(blake2b((','.join(map(str,u))).encode(),digest_size=16).digest())
                assert j==len(k)
                for f in range(3):matches[f][H[(f+1)%3]+H[(f+2)%3]].append((i,sg[(f+1)%3]*sg[(f+2)%3]))
            assert i+1==r
        for f,G in enumerate(matches):
            R=[p for p in G.values() if len(p)>1];out.append(dict(factor=f,groups=len(R),possible_savings=sum(len(q)-1 for q in R),pairs=R))
        z[p]=out;print(p,[(x['factor'],x['groups'],x['possible_savings']) for x in out],flush=True)
    (HERE/name).write_text(json.dumps(z,indent=2))

if __name__=='__main__':run(sys.argv[1:])
