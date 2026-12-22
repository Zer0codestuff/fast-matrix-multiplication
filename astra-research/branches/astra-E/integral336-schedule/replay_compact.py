#!/usr/bin/env python3
"""Tiny independent interpreter and exact checker for the final executable."""
import argparse,hashlib,json,operator,random
from pathlib import Path
from fractions import Fraction
from itertools import product

def run_linear(stage,values,zero,add,sub):
    assert len(values)==stage['inputs']
    v=[zero]+list(values)
    for op,a,b in stage['gates']:
        if op=='+':v.append(add(v[a],v[b]))
        else:
            assert op=='-';v.append(sub(v[a],v[b]))
    return [v[w] for w in stage['outputs']]

def evaluate(A,B,artifact,zero=0,add=operator.add,sub=operator.sub,mul=operator.mul):
    """Multiply two row-major flat lists of length 64 over any ring."""
    stages=artifact['stages']
    a=run_linear(stages['A'],A,zero,add,sub)
    b=run_linear(stages['B'],B,zero,add,sub)
    p=[mul(u,v) for u,v in zip(a,b,strict=True)]
    return run_linear(stages['out'],p,zero,add,sub)

def symbolic(stage):
    def f(A,B,sgn):
        C=dict(A)
        for k,b in B.items():
            C[k]=C.get(k,0)+sgn*b
            if not C[k]:del C[k]
        return C
    v=run_linear(stage,[{i:1} for i in range(stage['inputs'])],{},lambda a,b:f(a,b,1),lambda a,b:f(a,b,-1))
    return v

def match(A,B):
    if A==B:return 1
    assert A=={i:-v for i,v in B.items()}
    return -1

def add4(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def sub4(a,b):return tuple(x-y for x,y in zip(a,b,strict=True))
def mul4(a,b):return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j]for i,j in product(range(2),repeat=2))
def naive(A,B):
    z=(0,0,0,0)
    out=[]
    for i,j in product(range(8),repeat=2):
        v=z
        for k in range(8):v=add4(v,mul4(A[8*i+k],B[8*k+j]))
        out.append(v)
    return out

def main():
    here=Path(__file__).resolve().parent
    arg=argparse.ArgumentParser()
    arg.add_argument('--tape',type=Path,default=here/'executable-1047.json')
    arg.add_argument('--source',type=Path)
    p=arg.parse_args();raw=p.tape.read_bytes();doc=json.loads(raw);m=doc['detail']
    path=p.source or here.parents[1]/'astra-D'/m['source_file']
    xx=path.read_bytes();assert hashlib.sha256(xx).hexdigest()==m['source_sha256']
    ref=json.loads(xx)['term_factors']
    z=doc['stages']
    F,G,H=(symbolic(z[k]) for k in ('A','B','out'))
    assert len(F)==len(G)==len(ref)==336 and len(H)==64
    W=[dict()for _ in range(336)]
    for i,L in enumerate(H):
        for j,c in L.items():W[j][i]=c
    tensor=[0]*262144
    for i,(u,v,w) in enumerate(ref):
        u,v,w=({j:c for j,c in enumerate(t) if c}for t in (u,v,w))
        assert match(F[i],u)*match(G[i],v)*match(W[i],w)==1
        for j,k,h in product(F[i],G[i],W[i]):
            tensor[4096*j+64*k+h]+=F[i][j]*G[i][k]*W[i][h]
    expected=[0]*262144
    for i,j,k in product(range(8),repeat=3):expected[4096*(8*i+j)+64*(8*j+k)+8*i+k]=1
    assert tensor==expected
    counts=[len(z[k]['gates'])for k in ('A','B','out')]
    assert counts==doc['linear_counts'] and sum(counts)==doc['linear_total']
    rng=random.Random(20261222)
    for _ in range(12):
        A,B=([tuple(rng.randint(-7,7)for i in range(4))for j in range(64)]for x in range(2))
        assert evaluate(A,B,doc,zero=(0,0,0,0),add=add4,sub=sub4,mul=mul4)==naive(A,B)
    cmp=json.loads((here.parents[0]/'ordinary-mm8'/'cenk_hasan_exact_replay.json').read_text())['runs'][-1]
    d=dict(tape_sha256=hashlib.sha256(raw).hexdigest(),source_sha256=m['source_sha256'],exact_Brent_coefficients=len(tensor),
           individual_rank_terms_matched_up_to_redistributed_sign=336,noncommutative_M2Z_dense_fixtures=12,
           mul=336,add_sub_by_stage=counts,add_sub_total=sum(counts),
           Cenk_Hasan=dict(mul=cmp['products'],add_sub=cmp['add_sub']),extra_add_sub=sum(counts)-cmp['add_sub'],
           break_even_multiplication_cost_in_add_sub_units=str(Fraction(sum(counts)-cmp['add_sub'],cmp['products']-336)))
    out=here/'independent-replay.json';out.write_text(json.dumps(d,indent=2)+'\n')
    print(out,hashlib.sha256(out.read_bytes()).hexdigest(),json.dumps(d))
if __name__=='__main__':main()
