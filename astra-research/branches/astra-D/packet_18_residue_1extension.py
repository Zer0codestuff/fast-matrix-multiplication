"""Completely decide residue rank<=7 using codimension-one extensions of its B image."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
import json,contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import projective,echelon
def row_support(D,n,m):
    blocks=[]
    for i in range(n):
        X=[tuple(z[i*m:(i+1)*m]) for z in D]
        blocks.append(tuple(t for v in X for t in v))
    basis=[];ids=[]
    for i,v in enumerate(blocks):
        if len(echelon([*basis,v]))>len(basis):basis.append(v);ids.append(i)
    return ids
def T(d,n,m,rows,cols):
    return tuple(d[i*m+j] for i,j in product(rows,cols))
def q(v,B):
    for i,f in B.items():
        w=v[i]
        if w:v=tuple((a-w*b)%3 for a,b in zip(v,f))
    return v
def go(s):
    V=s['L'][1]['R']; n,m=s['dims'][2],s['dims'][0]
    A=row_support(V,n,m)
    U=tuple(tuple(r[i*m+j] for j,i in product(range(m),range(n))) for r in V)
    C=row_support(U,m,n)
    # Checked independent restriction to the two minimal factor supports.
    assert len(A)==s['L'][2]['rank'] and len(C)==s['L'][0]['rank']
    E=echelon([T(v,n,m,A,C) for v in V]);n0=s['L'][1]['rank'];assert len(E)==n0
    piv={next(i for i,v in enumerate(e) if v):e for e in E}
    G=defaultdict(list);K=[]
    for a,b in product(projective(len(A)),projective(len(C))):
        x=tuple(v*w%3 for v,w in product(a,b));h=q(x,piv)
        if any(h):
            c=next(z for z in h if z)
            G[tuple(z*c%3 for z in h)].append(x)
        else:K.append(x)
    cnt=Counter();witness=[]
    for keys,cols in G.items():
        r=len(echelon([*K,*cols]));cnt[r]+=1
        if r==n0+1 and len(witness)<3:witness.append(dict(key=keys,rank1_matrices=list(echelon([*K,*cols]))))
    return dict(ids=s['ids'],min_dims=[len(A),len(C)],compression_rows=A,compression_cols=C,
       rank1_in_image=len(K),extensions=len(G),rank_histogram=cnt,witness=witness)
D=Path('packet_18_residue_result.json');F=json.load(D.open())
out=[go(z) for z in F['rows']]
for x in out:print(x['ids'],x['rank_histogram'])
Path('packet_18_residue_1extension_result.json').write_text(json.dumps(dict(source=F['sha'],rows=out),indent=2)+'\n')
