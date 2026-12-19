"""One-pass exact dyadic tangent scan of a pinned public rank23 data archive."""
import argparse,sys,tarfile,json
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from fmm_dyadic_tangent_triples import tangent

def v2(n):
    n=abs(n);return (n&(-n)).bit_length()-1

def term(row):
    vv=[]
    for i,x in enumerate(row):
        if not x:continue
        if isinstance(x,int):p=x;q=1
        else:p,q=Fraction(x).as_integer_ratio()
        if p:vv.append((v2(p)-v2(q),i))
    if not vv:return None
    d=min(v[0] for v in vv)
    return sum(1<<j for t,j in vv if t==d),d

def bits(x):
    while x:
        v=x&(-x);yield v.bit_length()-1;x-=v

def verify(R):
    S=[0]*81
    for a,b,c in R:
        for i,j in product(bits(a),bits(b)):S[9*i+j]^=c
    T=[0]*81
    for i,j,k in product(range(3),repeat=3):
        T[9*(3*i+k)+(3*k+j)]|=1<<(3*j+i)
    assert S==T

def work(infile,out,limit):
    F=Path(out);c=Counter();heavy=Counter();hits=[]
    with tarfile.open(fileobj=infile,mode='r|gz') as h:
        for member in h:
            if not member.isfile() or '/schemes/' not in member.name or not member.name.endswith('.json'):continue
            u=h.extractfile(member);assert u is not None
            J=json.loads(u.read());K=[J[k] for k in 'uvw']
            assert all(len(R)==23 and all(len(r)==9 for r in R) for R in K)
            c['read']+=1
            X=[tuple(map(term,r)) for r in zip(*K)]
            assert all(all(x is not None for x in z) for z in X)
            val=[sum(x[1] for x in z) for z in X]
            if min(val)<0:
                c['has_polar_tensor_term']+=1
                heavy[(min(val),sum(x<0 for x in val),sum(x==min(val) for x in val))]+=1
            else:
                R=[tuple(x[0] for x in z) for v,z in zip(val,X) if v==0]
                assert len(R)==23
                verify(R)
                c['all_729_verified_mod2']+=1
                H=tangent(R)
                if H:
                    hits.append(dict(src=member.name,terms=R,matched=H,original=K))
                    c['matched_schemes']+=1;c['triples']+=len(H)
                    print('tangent',member.name,H,flush=True)
            if c['read']%5000==0:
                print(dict(c),flush=True)
                F.write_text(json.dumps(dict(counts=c,hits=hits,polar_tallies=[[list(x),y] for x,y in sorted(heavy.items())],complete=False),indent=2))
            if limit and c['read']>=limit:break
    F.write_text(json.dumps(dict(counts=c,hits=hits,polar_tallies=[[list(x),y] for x,y in sorted(heavy.items())],complete=not limit),indent=2))
    print(dict(c),flush=True)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=0);a=P.parse_args()
    work(sys.stdin.buffer,a.out,a.limit)
