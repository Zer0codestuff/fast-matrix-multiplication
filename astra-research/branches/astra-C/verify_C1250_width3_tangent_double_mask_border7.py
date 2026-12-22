#!/usr/bin/env python3
"""Replay the literal seven-product tangent double-cut from primary X8 term 2."""
import ast
from fractions import Fraction
from itertools import product
from collections import defaultdict
import json
from pathlib import Path

def read_x8():
    p=Path('../astra-E/F757_verify_width6_geometric_upper19.py')
    for s in ast.parse(p.read_text()).body:
        if isinstance(s,ast.Assign) and [z.id for z in s.targets if isinstance(z,ast.Name)]==['X8']:
            a,b,c=(ast.literal_eval(z) for z in s.value.args);break
    else: raise ValueError('X8')
    def term(s):
        return {(int(i),int(e)):Fraction(v) for i,e,v in [z.split(',') for z in s.split()]}
    C=[{} for _ in a]
    for j,s in c.items():
        for i,k,v in [x.split(',') for x in s.split()]:
            C[int(i)-1][j,int(k)]=Fraction(v)
    return list(zip(map(term,a),map(term,b),C))

def verify():
    W=read_x8()
    def substit(x):
        y=defaultdict(Fraction)
        for (i,p),v in x.items():
            assert i!=32
            if i==22:i=31;v=-v/2
            y[i,p]+=v
        return {k:v for k,v in y.items() if v}
    D=[(substit(a),b,c) for a,b,c in W]
    assert [i+1 for i,(a,b,c) in enumerate(D) if not a]==[2]
    D=[d for d in D if d[0]]
    E=defaultdict(Fraction); raw=negative=0
    for A,B,C in D:
        for (i,p),(j,q),(k,r) in product(A,B,C):
            E[i,j,k,p+q+r]+=A[i,p]*B[j,q]*C[k,r]
            raw+=1;negative+=p+q+r<0
    T={}
    for i,k,j in product(range(1,4),range(1,3),range(1,3)):
        u=10*i+k
        if u==32:continue
        T[(31 if u==22 else u,10*k+j,10*i+j,0)]=Fraction(-1,2) if u==22 else Fraction(1)
    assert len(T)==10
    assert {q:a for q,a in E.items() if a and q[-1]<=0}==T
    # Characteristic-free boundary rank model over residue field of a ruler:
    # cut vector rows (s,0), (t,s) give determinant s². No implicit division or sign.
    data=dict(tape_terms=len(D),raw_ordered_monomials=raw,raw_polar_occurrences=negative,
              negative_survivors=0,constant_survivors=len(T),positive_survivors=sum(bool(z) for k,z in E.items() if k[-1]>0),
              allowed_characteristics="zero or odd; coefficients in Z[1/2]")
    data["tape"]=[[[[i,e,str(v)] for (i,e),v in f.items()] for f in q] for q in D]
    Path('C-FMM-1250-WIDTH3-TANGENT-MASK-EXACT-BORDER7-UPPER.json').write_text(json.dumps(data,indent=2)+'\n')
    print({k:v for k,v in data.items() if k!='tape'})
if __name__=='__main__':verify()
