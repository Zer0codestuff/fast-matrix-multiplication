"""Certify rank-one elements in small thin slice spaces via Segre quadrics."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import gzip,json,sys
from pathlib import Path
import numpy as np
from merge_weighted_pairs_exact import load,read
from obstruction_collision_packet_ranks import fixed_basis
from koszul_collision_packet_bounds import rank as modrank
from scout_exact_double_shears import null_basis as unused
HERE=Path(__file__).resolve().parent
P=10000019


def exact_rows(R):
    B={};out=[]
    for r in R:
        v=list(map(F,r))
        for k,r0 in sorted(B.items()):
            c=v[k]
            if c:v=[x-c*y for x,y in zip(v,r0)]
        h=next((k for k,x in enumerate(v) if x),None)
        if h is None:continue
        c=v[h];B[h]=[x/c for x in v];out.append(list(r))
    return out,B


def kernel(A,n):
    _,B=exact_rows(A);R=[]
    for i in sorted(set(range(n))-set(B)):
        v=[F(0)]*n;v[i]=F(1)
        for j,r in sorted(B.items(),reverse=True):v[j]=-sum(r[k]*v[k] for k in range(j+1,n))
        R.append(v)
    return R


def wedges(A,i,j):
    return [(int(A[u,i])*int(A[v,j])-int(A[v,i])*int(A[u,j]))%P for u,v in combinations(range(len(A)),2)]


def find(q,axis):
    n=len(q);r=(axis+1)%3;s=(axis+2)%3;A=fixed_basis(q,r)[0];C=fixed_basis(q,s)[0];D=[dict(V[axis]) for w,V in q];I=sorted({k for d in D for k in d});
    W=[[w*V.get(k,0) for (w,_),V in zip(q,D,strict=True)] for k in I];B,_=exact_rows(W);b=len(B)
    pairs=[];cols=[];edge=set()
    for i,j in combinations(range(n),2):
        x,y=wedges(A,i,j),wedges(C,i,j);p=(np.multiply.outer(x,y)%P).ravel()
        if p.any():cols.append(p);pairs.append((i,j))
        else:edge.add((i,j))
    d=modrank(np.column_stack(cols)) if cols else 0
    if d<len(cols):return dict(axis=axis,slice_dimension=b,wedge_rank=d,wedge_nonzero_columns=len(cols),inconclusive=True)
    # All rank-one combinations must be supported on a clique in the zero-pair graph.
    Cs=[]
    for X in range(1,1<<n):
        V=frozenset(i for i in range(n) if (X>>i)&1)
        if all((i,j) in edge for i,j in combinations(sorted(V),2)):Cs.append(V)
    max_cliques=[V for V in Cs if not any(V<W for W in Cs)];out=[]
    for C0 in max_cliques:
        V=[list(x) for i,x in enumerate(zip(*B)) if i not in C0]
        for w in kernel(V,b):out.append([sum(x*y for x,y in zip(w,v)) for v in zip(*B)])
    R,_=exact_rows(out);r0=len(R)
    b0=dict(axis=axis,slice_dimension=b,wedge_rank=d,wedge_nonzero_columns=len(cols),candidate_rankone_span_max=r0,cliques=[sorted(x) for x in max_cliques],obstruction=r0<b)
    if r0==b:
        b0['rankone_span_basis']=[list(map(str,v)) for v in R]
    return b0


def run(p):
    path=HERE/(Path(p).name.removesuffix('.txt.gz')+'-koszul-packet-rank-obstructions.json');A=json.load(open(path));Q=[q for q in A if len(q['ids'])<=7 and q['koszul_lower']<len(q['ids']) and max(q['span_dims'])==len(q['ids'])-1];V={i for q in Q for i in q['ids']};G={}
    with gzip.open(p,'rt') as s:
        load(s)
        for i,L in enumerate(s):
            if i in V:G[i]=read(L)
    O=[];C=Counter()
    for q in Q:
        T=[G[i] for i in q['ids']];R=[find(T,j) for j,d in enumerate(q['span_dims']) if d==len(T)-1];c=next((r for r in R if r.get('obstruction')),None)
        C[(len(T),tuple(q['span_dims']),any(r.get('obstruction') for r in R))]+=1
        O.append(dict(ids=q['ids'],dims=q['span_dims'],rankone_loci=R))
    for k,v in sorted(C.items()):print(k,v,flush=True)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-rank-one-packet-loci.json')).write_text(json.dumps(O,indent=2))

if __name__=='__main__':run(sys.argv[1])
