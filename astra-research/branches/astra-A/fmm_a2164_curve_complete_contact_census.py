#!/usr/bin/env python3
'''Complete projective finite contacts of the exact five-term nonflip curve.'''
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import json
from fmm_a2160_exact_nonnative17_curve import plus,mul
from fmm_a1445_exact_finite_flip_breakpoints import roots

def main():
    F=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));G=json.load(open('FMM-A2159-nonnative17-atom5-result.json'));I=G['support'];T=[[[Q(v)for v in r]for r in t]for t in zip(*(F[k]for k in 'uvw'))]
    for i in range(3):G['basis'][i]=[[Q(v.get(str(j),0))for j in range(len(T[0][i]))]for v in G['basis'][i]]
    a,b,c,d=G['basis'][0];e,f,g,h=G['basis'][1];x,y,z=G['basis'][2];r=plus(b,a,-1);q=plus(f,g)
    W=[[(u,[Q(0)]*len(u))for u in t]for t in T]
    W[I[0]][1]=(e,q);W[I[1]][0]=(b,a);W[I[1]][1]=(f,q);W[I[2]][0]=(c,plus(c,r));W[I[3]][0]=(mul(d,-1),mul(a,-1));W[I[4]][1]=(h,plus(h,g,-1));
    D=[];V=[];P=[]
    for i,j in combinations(range(len(T)),2):
        for h in range(3):
            v,w=W[i][h];a,b=W[j][h]
            Q0=[]
            for k,l in combinations(range(len(v)),2):Q0.append((v[k]*a[l]-v[l]*a[k],v[k]*b[l]+w[k]*a[l]-v[l]*b[k]-w[l]*a[k],w[k]*b[l]-w[l]*b[k]))
            R=roots(Q0)
            if R is None:P.append((i,j,h));continue
            for u in R:
                if u==-1:continue
                if u==0:V.append((i,j,h));continue
                if all(t==0 for t in plus(v,w,u))or all(t==0 for t in plus(a,b,u)):raise ValueError(('zero',i,j,h,u))
                D.append([i,j,h,str(u)])
    print('persistent',P,'at zero',V,'new exact finite',D,flush=True)
    O=dict(persistent=P,native=V,new=D)
    Path('FMM-A2164-nonnative17-complete-finite-contact-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
