#!/usr/bin/env python3
from prepare_release4_flip_population import D
from residual_sat import system,solve,bits
from pathlib import Path
import json,itertools,sys
def main(name,selector):
    p=D/f'residual_release4_flip_population_201_case{selector}.in';X=list(map(int,p.read_text().split()));M=[X[1+3*i:4+3*i] for i in range(X[0])]
    B=[[v for v,a in system([r[m] for r in M]).values()] for m in range(3)]
    order=sorted(range(3),key=lambda j:-len(B[j]))
    A=[B[i] for i in order]
    ds=list(map(len,A));T=[[solve(system(a),r[mode]) for mode,a in zip(order,A)] for r in M]
    P=[sum((sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in T)%2)<<(ds[1]*i+j) for i in range(ds[0]) for j in range(ds[1])) for k in range(ds[2])]
    print(*ds);print(*P)
    (D/(name+'_release4_greedy_wide_case'+str(selector)+'_embedding.json')).write_text(json.dumps({'order':order,'basis':A,'dims':ds},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
