#!/usr/bin/env python3
"""Exact projective factor collisions along all verified rational rank48 axes."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import json,time
from residual_public_rank16_ambient_support import ambient_curve,roots
from residual_public_rank16_ambient_axis_emit import ambient,verify
from residual_public_rank16_verify_rational_curves import trim,add,mul,gcd,lcm,quo,evaluate,ev
from residual_public_rank16_dyadic_curves import reciprocal
from residual_public_rank16_two_step import decode
D=Path(__file__).resolve().parent
N='4x4x4_48_201'
def primitive(U):
    d=(F(1),)
    for a,b in U:d=lcm(d,b)
    Z=[mul(a,quo(d,b)) for a,b in U]
    g=()
    for a in Z:g=gcd(g,a)
    assert g
    return tuple(quo(a,g) for a in Z)
def cross(A,B):
    return [add(mul(A[i],B[j]),tuple(-x for x in mul(A[j],B[i]))) for i,j in combinations(range(len(A)),2)]
def vecinf(A):
    d=max(map(len,A))
    return [(v[-1],) if len(v)==d else () for v in A]
def main():
    H=json.loads((D/(N+'_residual_8cube.json')).read_text())
    Q0=[None]*48;nat=set(H['residual_ids'])
    for i,T in zip(H['frozen_ids'],H['frozen_tensor_factorization']):
        Q0[i]=[[((F(x),) if x else (), (F(1),)) for x in f] for f in T]
    L=json.loads((D/(N+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(N+'_public_rank16_verified_rational_curves_20.json')).read_text());Z={}
    for w in L:Z.setdefault(tuple(w['direction']),w)
    out=[]
    for d,w in Z.items():
        T=ambient_curve(decode(w['curves']),H['ambient_integer_embeddings'])
        Q=Q0[:]
        for j,t in zip(H['residual_ids'],T):Q[j]=t
        P=[[primitive(f) for f in t] for t in Q]
        data=Counter();conditional={};identical=[]
        for i,j in combinations(range(48),2):
            kind=('res/res' if i in nat and j in nat else 'anchor/res' if i in nat or j in nat else 'anchor/anchor')
            for m,(A,B) in enumerate(zip(P[i],P[j])):
                M=cross(A,B);g=()
                for a in M:
                    g=gcd(g,a)
                    if len(g)==1:break
                if not g:
                    data['generic',kind]+=1
                    identical.append((kind,i,j,m));continue
                for x in roots(g):conditional.setdefault(x,[]).append((kind,i,j,m))
                if not any(cross(vecinf(A),vecinf(B))):conditional.setdefault(None,[]).append((kind,i,j,m))
        Y={}
        for x,S in conditional.items():
            xx=str(x) if x is not None else 'infinity'
            TT=T if x is not None else [[[reciprocal(a,b) for a,b in f] for f in t] for t in T]
            X=evaluate(TT,F(0) if x is None else x)
            if X is not None and len(X)==16:verify(ambient(X,H));good=True
            else:good=False
            Y[xx]={'proper_rank48':good,'collisions':S}
            for kind,i,j,m in S:data['finite_valid' if good else 'not_finite_termwise',kind]+=1
        print('axis',d,'collision counts',dict(data),'conditional',[(x,y['proper_rank48'],len(y['collisions'])) for x,y in Y.items()],flush=True)
        out.append({'axis':d,'counts':{','.join(k):v for k,v in data.items()},'generic':identical,'conditionals':Y})
    (D/(N+'_rank48_rational_axis_projective_collisions.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
