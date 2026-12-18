"""Look for a pole-free full-rank ordinary-offdiagonal retraction of projected y."""
from itertools import product, permutations
from time import perf_counter
from pathlib import Path
import json
from sympy import Poly,QQ,symbols
import five_cut_symbolic as z
from five_cut_symbolic import K,m,co,init,row_options
from five_cut_symbolic_relations import as_tuple
from six_cut_partial_symbolic import PartialCut
HERE=Path(__file__).resolve().parent

def det(A):
    A=[list(v) for v in A];n=len(A);out=z.one
    for i in range(n):
        k=next((k for k in range(i,n) if A[k][i]),None)
        if k is None:return z.zero
        if k!=i:A[i],A[k]=A[k],A[i];out=-out
        x=A[i][i];out*=x
        for k in range(i+1,n):
            if not A[k][i]:continue
            u=A[k][i]/x
            for j in range(i+1,n):
                if A[i][j]:A[k][j]-=u*A[i][j]
            A[k][i]=z.zero
    return out

def run(k):
    t0=perf_counter();init(5);Q=json.load(open(HERE/'six-cut-partial-scout-d9.json'));P=PartialCut(Q['results'][4],Q['d']);z.cuts.append(P)
    Pi=as_tuple(next(x['pivot'] for x in json.load(open(HERE/'five-cut-symbolic-relations.json')) if x.get('factor')==0))
    V=[(a,b,u,v) for (a,b),(u,v) in product(product(range(2),repeat=2),permutations(range(6,6+k),2))]
    U=[(k,u,v) for k,(u,v) in product(range(4),permutations(range(6,6+k),2))];out=[]
    for j in range(3):
        A=[];delta=0
        for a,b,u,v in V:
            row=[]
            for l,x,y in U:
                o=co(6,j,('bulk_y',(x,y),l),(a,u),(b,v))
                if j==0:o+=(1 if l in (0,3) else -1)*co(6,0,Pi,(a,u),(b,v))/3
                delta+=o!=co(0,j,('bulk_y',(x,y),l),(a,u),(b,v))
                row.append(o)
            A.append(row)
        f=det(A);f0=Poly(f.numer.as_expr(),symbols('m'),domain=QQ) if f else None
        obj=dict(mode=j,dimension=len(A),determinant=str(f),integer_numerator_roots=None if not f0 else [str(q) for q in f0.ground_roots() if q.q==1],changed_coefficients=delta)
        out.append(obj);print(obj,'sec',round(perf_counter()-t0,1),flush=True)
    (HERE/f'bulk-y-symbolic-offdiag-retraction-{k}vertices.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
