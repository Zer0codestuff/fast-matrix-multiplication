#!/usr/bin/env python3
'''Independent direct Koszul verification of the modest original subtotals.'''
from pathlib import Path
from collections import Counter
import json,random
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact,test
p,F=next(load());F=list(map(enc,F));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));R=json.load(open('FMM-A2115-six-crossing-actual-subtotals-result.json'));S=[];C=Counter();T={};P=E['packets'];assert p==E['source']==R['source']
for I,Q,D,r in R['rows']:
    if Q[0]!='physical pins + exact local lower':continue
    A,dim=compact(tensor([F[j]for i in I for j in P[i]]));z=(dim,frozenset(A),r)
    if z not in T:T[z]=test(A,dim,r)
    c=T[z];C[len(I),bool(c)]+=1
    S.append([I,r,D,c]);
print('direct original Koszul, without any pins',sorted(C.items()),'actual projective tensors',len(T),flush=True)
Path('FMM-A2118-direct-six-local-checks-result.json').write_text(json.dumps(dict(source=p,rows=S,tally=[[i,n]for i,n in sorted(C.items())]))+'\n')
