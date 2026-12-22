#!/usr/bin/env python3
'''Inspect the new genuine five-product tangent on the nonnative 17 chart.'''
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from flint import fmpq_mat as M
import json
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic


def main():
    F=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));R=json.load(open('FMM-A2158-nonnative17-component-replay-result.json'));T=[[[Q(v)for v in r]for r in t]for t in zip(*(F[k]for k in 'uvw'))]
    A0={tuple(a):v for a,v in zip(R['variables'],R['nonflip_short'][0])if v};I=sorted({i for i,h,j in A0});S=[T[i]for i in I];L=[elim([vec_dic(t[h])for t in S])for h in range(3)];d=[len(v)for v,R0 in L];G=[];G1=[]
    for i in I:
        H=[];H1=[]
        for h,(B,U)in enumerate(L):
            v=vec_dic(T[i][h]);s,y=U(v);assert not s;H.append([y.get(j,0)for j in range(len(B))]);v={(k):A0.get((i,h,k),0)for k in range(len(T[i][h]))};s,y=U(v);assert not s;H1.append([y.get(j,0)for j in range(len(B))]);
        G.append(H);G1.append(H1)
    W=exact_tensor(G)
    # degree-one Koszul (2 per rank-one summand) in each held axis.
    ranks=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;P=list(product(range(d[a]),range(d[h])));Q0=[(i,j,k)for i,j in [(0,1),(0,2),(1,2)]for k in range(d[b])] if d[h]==3 else []
        Mat=[]
        for i,j in P:
            row=[]
            for k,l,r in Q0:
                c=W.get((k,i,r)if h==0 else (r,k,i)if h==1 else (i,r,k),0)if j==l else -W.get((l,i,r)if h==0 else (r,l,i)if h==1 else (i,r,l),0)if j==k else 0
                row.append(c)
            Mat.append(row)
        z=M([[str(x)for x in r]for r in Mat]);ranks.append(dict(hold=h,rank=z.rank(),det=str(z.det())if z.nrows()==z.ncols() else None))
    print('support',I,'dims',d,'terms',G,'slopes',G1,'Koszul',ranks,flush=True)
    Path('FMM-A2159-nonnative17-atom5-result.json').write_text(json.dumps(dict(support=I,d=d,local=[[[str(x)for x in r]for r in y]for y in G],slope=[[[str(x)for x in r]for r in y]for y in G1],basis=[[{str(i):str(x)for i,x in v.items()}for v in w]for w,R0 in L],ranks=ranks),indent=2)+'\n')
if __name__=='__main__':main()
