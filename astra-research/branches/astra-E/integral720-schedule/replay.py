#!/usr/bin/env python3
"""Independent stdlib-only tester for the published/owner's rectangular bilinear maps."""
import argparse,hashlib,json,operator,random
from pathlib import Path
from fractions import Fraction
from itertools import product
from array import array
HERE=Path(__file__).resolve().parent
SHAPE=(8,12,12)
SIZES=(96,144,96)

def run_linear(stage,values,zero,add,sub):
    assert len(values)==stage['inputs']
    v=[zero]+list(values)
    for op,a,b in stage['gates']:
        assert 0<=a<len(v) and 0<=b<len(v)
        if op=='+':v.append(add(v[a],v[b]))
        else:
            assert op=='-';v.append(sub(v[a],v[b]))
    assert all(0<=j<len(v)for j in stage['outputs'])
    return [v[w] for w in stage['outputs']]

def evaluate(A,B,artifact,zero=0,add=operator.add,sub=operator.sub,mul=operator.mul):
    """Multiply 8x12 and 12x12 row-major matrices, preserving A-before-B multiplication."""
    stages=artifact['stages']
    a=run_linear(stages['A'],A,zero,add,sub)
    b=run_linear(stages['B'],B,zero,add,sub)
    return run_linear(stages['out'],[mul(u,v)for u,v in zip(a,b,strict=True)],zero,add,sub)

def symbolic(stage):
    def f(A,B,sgn):
        C=dict(A)
        for k,b in B.items():
            C[k]=C.get(k,0)+sgn*b
            if not C[k]:del C[k]
        return C
    return run_linear(stage,[{i:1} for i in range(stage['inputs'])],{},lambda a,b:f(a,b,1),lambda a,b:f(a,b,-1))

def match(A,B):
    if A==B:return 1
    assert A=={i:-v for i,v in B.items()}
    return -1

def add4(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def sub4(a,b):return tuple(x-y for x,y in zip(a,b,strict=True))
def mul4(a,b):return tuple(a[2*i]*b[j]+a[2*i+1]*b[2+j]for i,j in product(range(2),repeat=2))
def naive(A,B):
    z=(0,0,0,0);out=[]
    for i,k in product(range(8),range(12)):
        v=z
        for j in range(12):v=add4(v,mul4(A[12*i+j],B[12*j+k]))
        out.append(v)
    return out

def refread(path,digest):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest
    x=json.loads(raw)
    if 'term_factors' in x:return tuple(x['term_factors'])
    assert x['n']==[8,12,12] and x['m']==735 and x['z2'] is False
    return x['u'],x['v'],[[v[8*j+i]for i,j in product(range(8),range(12))]for v in x['w']]

def verify(f):
    raw=f.read_bytes();d=json.loads(raw);m=d['detail'];st=d['stages']
    n=d['retained_scalar_products']
    A,B,C=(symbolic(st[k])for k in ('A','B','out'))
    assert len(A)==len(B)==n and len(C)==96
    zz=[{}for _ in range(n)]
    for i,L in enumerate(C):
        for j,c in L.items():zz[j][i]=c
    ref=(HERE if n==735 else HERE.parents[1]/'astra-D')/m['source_file'] if 'source_file'in m else None
    pin=refread(ref,m['source_sha256']) if ref else None
    Z=[0]*(96*144*96)
    for i,(a,b,c) in enumerate(zip(A,B,zz,strict=True)):
        assert a and b and c
        if pin:
            sign=1
            for v,w in zip((a,b,c),(v[i]for v in pin),strict=True):sign*=match(v,{j:u for j,u in enumerate(w)if u})
            assert sign==1
        for j,k,h in product(a,b,c):Z[(144*j+k)*96+h]+=a[j]*b[k]*c[h]
    nz={(144*(12*i+j)+(12*j+k))*96+(12*i+k)for i,j,k in product(range(8),range(12),range(12))}
    assert all(u==(h in nz)for h,u in enumerate(Z))
    count=[len(st[k]['gates'])for k in ('A','B','out')]
    assert count==d['linear_counts'] and sum(count)==d['linear_total']
    rnd=random.Random(107135)
    for _ in range(12):
        A,B=([tuple(rnd.randint(-5,5)for _ in range(4))for x in range(q)]for q in (96,144))
        assert evaluate(A,B,d,zero=(0,0,0,0),add=add4,sub=sub4,mul=mul4)==naive(A,B)
    mutation=None
    if pin:
        from copy import deepcopy
        mutant=deepcopy(d);ta=mutant['stages']['A'];u=ta['outputs'][0];ta['outputs'][0]=0
        assert u!=0
        assert evaluate(A,B,mutant,zero=(0,0,0,0),add=add4,sub=sub4,mul=mul4)!=naive(A,B)
        mutation='delete first factor: dense noncommutative test detects mutant'
    return dict(tape=f.name,sha256=hashlib.sha256(raw).hexdigest(),product_count=n,add_sub_part=count,
        add_sub_total=sum(count),termwise_match=n if pin else None,exact_ordered_coefficients=len(Z),
        nonzero_target_coefficients=len(nz),errors=0,dense_M2Z_cases=12,mutation=mutation)

def main():
    p=argparse.ArgumentParser();p.add_argument('tapes',nargs='*',type=Path);opts=p.parse_args()
    res=[verify(q)for q in opts.tapes or [HERE/'executable-720.json',HERE/'executable-735.json',HERE/'executable-CH735.json']]
    a,b=min((q for q in res if q['product_count']==720),key=lambda q:q['add_sub_total']),min((q for q in res if q['product_count']==735),key=lambda q:q['add_sub_total'])
    d=dict(runs=res,matched_comparison=dict(difference_in_products=b['product_count']-a['product_count'],
        difference_in_add_sub=a['add_sub_total']-b['add_sub_total'],
        equal_weight_total=[a['product_count']+a['add_sub_total'],b['product_count']+b['add_sub_total']],
        break_even_product_cost=str(Fraction(a['add_sub_total']-b['add_sub_total'],b['product_count']-a['product_count'])),baseline=b['tape']))
    f=HERE/'replay-receipt.json';f.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d,indent=2))
if __name__=='__main__':main()
