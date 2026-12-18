"""Exact d19 E20+B anchor-completion pair-map scan in three marked orbit quotients."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
import os,sys,json
from scout_E28_with_B_oblique_crop import B,HERE,circuit,section
from complete_fmm_crop import rows
from e12_circuit import N
import finite_e20_d13_orbit_kernel as orbit
from finite_e20_d13_orbit_kernel import marked,axes
# Preserve the coordinates captured by row() when computing a nullspace.
import inspect
_namespace=dict(orbit.__dict__)
exec(inspect.getsource(orbit.scout).replace("X,n0=B.nullspace()", "NS,n0=B.nullspace()").replace("int(X[i,k])", "int(NS[i,k])"),_namespace)
scout=_namespace["scout"]
from evaluate_mod_fmm import clone
from modular_common_factor import SparseRows
from certify_e20_boundary_completion import canon as label_canon,coords as boundary_coords,key_coords,load_map,tag
from five_cut_symbolic import eval_at


def keys(D,d):
    n=D['d'];X=load_map();A,C=boundary_coords(d);Z={k:str(eval_at(q,d-6)) for k,q in X.items()}
    M=[]
    for r in C:
        M.append([[i,Z[z]] for i,(u,v) in enumerate(product(C,A)) if (z:=key_coords(r,u,v)) in Z and Z[z]!='0'])
    return dict(d=d,source_shape=[2*d-5,2*d,2*d-1],cut_axis=0,deleted_coordinate=0,partner_coordinate=1,completion_rows=M)


def structure(P,d,tags):
    d0=P['d'];vanish={label_canon(tag(t,d0))[0]:J for t,J in P['vanish']};L=[]
    groups={}
    for G in P['groups']:
        for (u,v),z in G['pairs']:
            h,k=map(lambda t:label_canon(tag(t,d0))[0],(u,v));groups[h]=k,z
    for t in tags:
        u=tag(t,d);h,M=label_canon(u)
        if h in vanish:L.append((t,vanish[h]))
    J=[];idx=set(tags)
    def raw(k):return k[0],tuple(d if i==-1 else d-1 if i==5 else i if i<5 else i-1 for i in k[1]),k[2]
    for t in tags:
        h,M=label_canon(tag(t,d))
        if h not in groups:continue
        k,z=groups[h];M={y:x for x,y in M.items()};u=raw((k[0],tuple(M.get(i,i) for i in k[1]),k[2]))
        if u not in idx:
            v=u[1];u=next((u[0],v[i:]+v[:i],u[2]) for i in range(len(v)) if (u[0],v[i:]+v[:i],u[2]) in idx)
        J.append(([t,u],z))
    return dict(d=d,vanish=L,groups=[dict(mode=1,pairs=J)])


def data(d):
    start=perf_counter();D=json.load(open(B/'CROP-COMPLETION-E20-d19-COORDINATES.json'));P=json.load(open(B/'E20-COMPLETION-STRUCTURE-d19.json'));cwd=Path.cwd();os.chdir(B)
    try:ra=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    if d!=19:D=keys(D,d);P=structure(P,d,ra[-1])
    shape,T,O,W,tag,s=section(ra,D);idx={t:i for i,t in enumerate(tag)};Q=set()
    def i(t):return idx[t[0],tuple(t[1]),t[2]]
    row=[rows(t) for t in T]
    for t,J in P['vanish']:
        k=i(t);assert all(not row[j](O[j][k]) for j in J);Q.add(k)
    for G in P['groups']:
        j=G['mode'];assert j==1
        for pair,zero in G['pairs']:
            h,k=map(i,pair);assert h not in Q and k not in Q and not zero and len(pair)==2
            c=W[k]/W[h]
            for j in (0,2):
                x,y=row[j](O[j][h]),row[j](O[j][k]);assert x and y and x.keys()==y.keys()
                t=min(x);r=y[t]/x[t];assert all(y[t]==r*v for t,v in x.items());c*=r
            O[1][h]=(N(T[1],O[1][h])+c*N(T[1],O[1][k])).x;assert O[1][h];Q.add(k)
    S=tuple(j for j in range(len(tag)) if j not in Q);assert len(S)==(8*d**3+36*d**2+34*d+12)//3-60*d-3,(len(S),d)
    print('postmerge',shape,len(S),'seconds',round(perf_counter()-start,1),flush=True)
    return shape,T,O,W,[tag[i] for i in S],S


def prepare(d,p,m,Z):
    A,T,U,W,tags,S=Z;G=defaultdict(list)
    for i,k in zip(S,tags):G[marked(k,d,m)[0]].append(i)
    R=[(G[k][0],len(G[k]),k) for k in sorted(G)];V,Q=zip(*(clone(t,o,p) for t,o in zip(T,U)),strict=True)
    F0=[SparseRows(t,p) for t in V];A0=axes(d);assert A0[0][0]==(0,0);A0[0].pop(0);assert list(map(len,A0))==list(A)
    coord=[list(product(A0[i],A0[(i+1)%3])) for i in range(3)]
    assert all(marked(k,d,m)[1]==len(G[marked(k,d,m)[0]]) for k in tags)
    return A,T,U,W,V,Q,R,G,F0,coord


def main(d,p,ms,js):
    Z=data(d);all=[]
    for m in ms:
        Q=prepare(d,p,m,Z)
        for j in js:
            q=scout(d,p,m,j,Q);all.append(q)
            (HERE/f'E20-B1-postmerged-pair-kernels-d{d}-p{p}-m{"-".join(map(str,ms))}.json').write_text(json.dumps(all,indent=2)+'\n')

if __name__=='__main__':
    d,p=int(sys.argv[1]),int(sys.argv[2]);ms=list(map(int,sys.argv[3].split(','))) if len(sys.argv)>3 else [0,1,2,3];js=list(map(int,sys.argv[4].split(','))) if len(sys.argv)>4 else [0,1,2];main(d,p,ms,js)
