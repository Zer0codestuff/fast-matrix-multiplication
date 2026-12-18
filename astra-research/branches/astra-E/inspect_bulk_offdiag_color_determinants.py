"""Find rigidity signatures of all 4x4 colour pencils in the triangle."""
from collections import Counter,defaultdict
from itertools import product,permutations
from fractions import Fraction as F
from pathlib import Path
import json
from sympy import symbols,Matrix,Poly,QQ,factor_list
from verify_abstract_triangle_packet_ranks import abstract
HERE=Path(__file__).resolve().parent

def run():
    X=list(product(range(4),permutations(range(3),2)));Y=[((0,1),(1,2),(2,0)).index(e) if e in ((0,1),(1,2),(2,0)) else -1 for b,e in X];T=abstract(3);C=defaultdict(F)
    for w,V in T:
        for (i,u),(j,v),(l,t) in product(*V):
            if min(Y[i],Y[j],Y[l])>=0:C[Y[i],Y[j],Y[l],X[i][0],X[j][0],X[l][0]]+=w*u*v*t
    out=[];v=symbols('a:4')
    for p in (p for p in product(range(3),repeat=3) if len(set(p))>1):
        for j in range(3):
            r,s=(j+1)%3,(j+2)%3;Z=[[0]*4 for _ in range(4)]
            for c in product(range(4),repeat=3):
                Z[c[r]][c[s]]+=v[c[j]]*C[p+c]
            A=Matrix(Z);D=A.det();b,l=factor_list(D);F0=[]
            for g,d in l:
                G=Poly(g,*v,domain=QQ);F0.append((str(g),d,G.total_degree()))
            row=dict(edge_pattern=p,slice_mode=j,det=str(D),factors=F0)
            out.append(row)
    (HERE/'abstract-triangle-offdiag-color-determinants.json').write_text(json.dumps(out,indent=2))
    print(Counter(tuple((a,b) for _,a,b in q['factors']) for q in out),flush=True)
    for p in ((0,0,1),(0,1,0),(0,1,1),(0,1,2),(0,2,1)):
        print(p,[(q['slice_mode'],q['factors']) for q in out if q['edge_pattern']==p],flush=True)
if __name__=='__main__':run()
