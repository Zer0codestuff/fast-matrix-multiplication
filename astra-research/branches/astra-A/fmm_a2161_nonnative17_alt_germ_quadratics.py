#!/usr/bin/env python3
'''Compute exact mixed obstructions of the new one-dimensional nonflip and pair.'''
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat
from fmm_a2152_open_core_quadratic_flip_obstructions import elimination,get_terms,Q2

def main():
    z=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));R=json.load(open('FMM-A2158-nonnative17-component-replay-result.json'));F=[[[Q(v)for v in r]for r in t]for t in zip(*(z[k]for k in 'uvw'))]
    d=R['dims'];P,I=varidx(F);J,D=jac(F,d,I);D0=flips(F,I,P);N=[u for *t,u in D0]+[v for v in R['nonflip_short']];assert mat(N,len(I)).rank()==3==len(N)
    W=[get_terms(F,x,I)for x in N];Y=[[{i:x for i,x in enumerate(v)if x}for v in t]for t in F];red,rr=elimination(D);assert rr==541
    H=[]
    for i,j in combinations_with_replacement(range(len(N)),2):
        y=Q2(Y,W[i],W[j],d,i==j);c=red(y)
        H.append([i,j,len(y),[[k,str(x)]for k,x in sorted(c.items())]])
    print('flips', [x[:3]for x in D0], 'quadratic residuals',[(i,j,v,p)for i,j,v,p in H if p],flush=True)
    V=[{k:Q(x)for k,x in p}for i,j,v,p in H if p];S=(elimination(V)[1] if V else 0)
    Path('FMM-A2161-nonnative17-alt-germ-quadratics-result.json').write_text(json.dumps(dict(flips=[x[:3]for x in D0],rank=S,quadratic=H),indent=2)+'\n')
if __name__=='__main__':main()
