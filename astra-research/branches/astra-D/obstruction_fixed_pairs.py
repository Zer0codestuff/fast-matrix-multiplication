"""Finite field lower bound on pair edits needed to turn Wells 313 into an integral scheme."""
from __future__ import annotations
from verify_tensor import read
import argparse, itertools, json, math
from pathlib import Path

def plus(v,w):
    a,b=v;c,d=w
    return ((a&~(c|d))|(c&~(a|b))|(b&d),(b&~(c|d))|(d&~(a|b))|(a&c))
def pivot(v):return (v[0]|v[1]).bit_length()-1
def put(b,v):
    while (j:=pivot(v))>=0:
        if v[1]>>j&1:v=v[::-1]
        if j not in b:
            b[j]=v[::-1]
            return True
        v=plus(v,b[j])
    return False

def primitive(u):
    g=math.gcd(*(v for i,v in u))
    if g<=0:raise ValueError('zero coefficient vector')
    return [(i,v//g) for i,v in u]

def figure(f,q,b):
    v=[0,0]
    for i,x in f:
        for j,y in q:
            h=x*y%3
            if h:v[h-1] |= 1<<(i*b+j)
    return tuple(v)

def calc(dims,terms):
    m,n,p=dims
    targets=[defaultdict(list) for _ in range(3)]
    shap=(m*n,n*p,p*m)
    for i,j,k in itertools.product(range(m),range(n),range(p)):
        row=(i*n+j,j*p+k,k*m+i)
        for t in range(3):targets[t][row[t]].append((row[(t+1)%3],row[(t+2)%3]))
    tes=[]
    for t in range(3):
        g={}
        U,V=(t+1)%3,(t+2)%3
        b=shap[V]
        pp=[figure(primitive(w[U+1]),primitive(w[V+1]),b) for w in terms]
        for col in pp:put(g,col)
        r=len(g)
        out=[]
        extra=[]
        for i,col in sorted(targets[t].items()):
            x=(sum(1<<(j*b+k) for j,k in col),0)
            if put(g,x):extra.append(i)
        tes.append(dict(new_fully_free_axis='UVW'[t],fixed_pair='UVW'[U]+'UVW'[V],pair_rank=r,
                        rank_after_target=len(g),necessary_changed_pairs=len(extra),
                        target_witness_basis=extra))
    return tes
from collections import defaultdict
a=argparse.ArgumentParser(description=__doc__);a.add_argument('file');a.add_argument('--out')
args=a.parse_args();d,t,r,l,h=read(args.file)
ans=dict(shape=d,rank=len(t),source_layout=l,sha256_uncompressed=h,modulus=3,result=calc(d,t))
if args.out:
    with Path(args.out).open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
print(json.dumps(ans,indent=2))
