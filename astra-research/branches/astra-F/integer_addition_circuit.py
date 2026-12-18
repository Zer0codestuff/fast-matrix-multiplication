#!/usr/bin/env python3
"""Greedy exact integer addition/subtraction circuits for the 50-product completion."""
from collections import defaultdict, Counter
from math import copysign
from pathlib import Path
import itertools,json,random
from sys import argv
from verify_fmm_f01_completion import full_tensors


def sign(x):return 1 if x>0 else -1

def make(rows,seed,style):
    n=len(rows[0]);work=[{i:c for i,c in enumerate(row) if c} for row in rows];G=[];rng=random.Random(seed)
    while True:
        f=defaultdict(list)
        for r,v in enumerate(work):
            X=sorted(v.items())
            for i,c in X:
                if abs(c)>=2:f[(i,i,1)].append((r,c//2 if c>0 else -((-c)//2)))
            for (i,c),(j,d) in itertools.combinations(X,2):
                f[(i,j,sign(c)*sign(d))].append((r,sign(c)*min(abs(c),abs(d))))
        opts=[]
        for k,r in f.items():
            v=sum(abs(s) for _,s in r)
            if v<2:continue
            # Secondary preferences are experiments only; signs and totals are certified below.
            q=v
            if style==1:q+=len(r)*.025
            if style==2:q+=(k[0]==k[1])*.15
            if style==3:q+=max(0,k[1]-n)*0.004
            opts.append((q+rng.random()*(0.6 if style!=4 else 1.4),k,r))
        if not opts:break
        _,(i,j,c),r=max(opts);k=n+len(G);G.append((i,1,j,c))
        for l,count in r:
            v=work[l]
            v[i]-= count
            v[j]-= count*c
            for u in (i,j):
                if u in v and not v[u]:del v[u]
            v[k]=count
    O=[]
    for w in work:
        terms=[(j,sign(v)) for j,v in sorted(w.items()) for _ in range(abs(v))]
        if not terms:O.append(None);continue
        i,x=terms[0]
        for j,y in terms[1:]:
            G.append((i,x,j,y));i=n+len(G)-1;x=1
        O.append((i,x))
    data={'inputs':n,'gates':G,'outputs':O,'seed':seed,'heuristic':style}
    return data


def check(rows,d):
    n=d['inputs'];Z=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    for i,a,j,b in d['gates']:
        assert 0<=i<len(Z) and 0<=j<len(Z) and a in (-1,1) and b in (-1,1)
        Z.append(tuple(a*x+b*y for x,y in zip(Z[i],Z[j])))
    result=[]
    for Q in d['outputs']:
        if Q is None:result.append((0,)*n);continue
        i,a=Q;assert 0<=i<len(Z) and a in (-1,1)
        result.append(tuple(a*x for x in Z[i]))
    assert result==[tuple(x) for x in rows]
    return len(d['gates'])


def basis_maps(T):
    return [[t[0] for t in T],[t[1] for t in T],[[t[2][i] for t in T] for i in range(16)]]


def optimize(T,count):
    maps=basis_maps(T);rec=[]
    for i,rs in enumerate(maps):
        qq=None
        for k in range(count):
            z=make(rs,3001+2000*i+k,k%5)
            if qq is None or len(z['gates'])<len(qq['gates']):qq=z
        check(rs,qq);rec.append(qq)
    return {'products':len(T),'additions_by_map':[len(x['gates']) for x in rec],
            'addin_total':sum(len(x['gates']) for x in rec),'maps':rec,
            'naive_additions_counting_doublings':sum(max(0,sum(map(abs,r))-1) for rs in maps for r in rs)}


def main():
    src=argv[1] if len(argv)>1 else 'at50_integer_factors.json'
    kind=Path(src).stem;T=json.loads(Path(src).read_text());ts=T.get('terms',T.get('output'));C,U=full_tensors(ts);assert C==U
    r=optimize(ts,int(argv[2]) if len(argv)>2 else 35)
    Path(kind+'_addition_circuit.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    print({k:v for k,v in r.items() if not isinstance(v[0] if isinstance(v,list) and v else None,dict)},flush=True)

if __name__=='__main__':main()
