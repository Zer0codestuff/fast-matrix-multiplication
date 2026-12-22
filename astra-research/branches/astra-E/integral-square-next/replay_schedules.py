#!/usr/bin/env python3
"""Portable exact recipe replay: all gates, all factor coefficients and all eight counts."""
import gzip
import hashlib
import json
from pathlib import Path
from replay_archives import PAC

def stage(st, n_in, n_out):
    if (st['inputs'], len(st['outputs'])) != (n_in,n_out):
        raise ValueError('bad stage dimensions')
    nodes = [{}]+[{i:1} for i in range(n_in)]
    for op,a,b in st['gates']:
        if op not in ('+', '-') or not (0 <= a < len(nodes) and 0 <= b < len(nodes)):
            raise ValueError('non-topological or invalid gate')
        val = nodes[a].copy()
        for i,k in nodes[b].items():
            v=val.get(i,0)+(k if op=='+' else -k)
            if v: val[i]=v
            else: val.pop(i,None)
        nodes.append(val)
    if any(not (0 <= x < len(nodes)) for x in st['outputs']):
        raise ValueError('invalid output index')
    return [nodes[x] for x in st['outputs']]

def sign(a,b):
    if a==b:return 1
    if a=={x:-y for x,y in b.items()}:return -1
    raise ValueError('factor was changed')

H=Path(__file__).resolve().parent
def run():
    out=[]
    for n,r,k,s,p,q in PAC:
        info=json.loads((H/f'arithmetic-{r}-{s}.json').read_text())
        for m,prefix,pin,c in zip((r,s),(k,'control-unpaired'),(p,q),info,strict=True):
            f=H/f'{prefix}-{n}-m{m}.json.gz'
            x=H/f'executable-{n}-m{m}.json.gz'
            old=f.read_bytes(); new=x.read_bytes()
            if hashlib.sha256(old).hexdigest()!=pin or hashlib.sha256(new).hexdigest()!=c['executable_sha256']                or f.name!=c['source'] or x.name!=c['executable']:
                raise ValueError('SHA/filename mismatch')
            B=json.loads(gzip.decompress(old))['factors']
            A=json.loads(gzip.decompress(new))['stages']
            F=stage(A['A'],n*n,m);G=stage(A['B'],n*n,m);O=stage(A['out'],m,n*n)
            T=[{} for _ in range(m)]
            for j,row in enumerate(O):
                for i,v in row.items(): T[i][j]=v
            for z,e in zip(zip(F,G,T,strict=True),B,strict=True):
                a,b,c_=map(dict,e)
                if sign(z[0],a)*sign(z[1],b)*sign(z[2],c_)!=1:
                    raise ValueError('product sign changed')
            counts=[len(A[k]['gates'])for k in ('A','B','out')]
            if counts!=c['add_sub_by_stage'] or sum(counts)!=c['add_sub_total'] or c['products']!=m:
                raise ValueError('count mismatch')
            e=c['extra_sign_ops']
            if sum(op=='-' and a==0 for op,a,b in A['out']['gates'])!=e:
                raise ValueError('unary sign count mismatch')
            out.append(dict(n=n,products=m,add_sub_by_stage=counts,add_sub_total=sum(counts),
                unary_negations_included=e,exact_termwise_reconstruction=m,source_sha256=pin,tape_sha256=c['executable_sha256']))
    return out

if __name__=='__main__':print(json.dumps(run(),indent=2))
