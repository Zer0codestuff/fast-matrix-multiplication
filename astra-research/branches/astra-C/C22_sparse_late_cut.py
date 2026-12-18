"""Exact sparse row/column completion of a materialized rational tensor witness."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys
from pathlib import Path
import numpy as np
from C22_pair_optimize import BASE,wire_read
from lita_multi_cut import scaled_inverse
from lita_exact_block_rank import dense,normalize,add,write
from C22_symbolic_six import E_symbolic,E_labels
from C22_symbolic_mine_A import as_tuple
from C22_six_cut_parametric import labels

def history_ids(n,stage):
    n0=n-6;d=n//2;A=labels(d);Z=E_labels(d);L=[json.loads((BASE/f).read_text())['deaths'] for f in ('C-FMM-26-symbolic-six-k3.json',)+ (('C-FMM-27-symbolic-seventh.json',) if stage=='flat' else ('C-FMM-27-symbolic-seventh-mixed.json',) if stage=='mixed' else ())];K={as_tuple(q) for l in L for q,ax,v in l};
    border={A['B',r,j] for r in (0,2,3) for j in [14,16,15,23,0]};ghost={A['E',1,4,j] for j in (4,5,9,11)};fresh=list(range(-1,-13,-1))
    if stage=='mixed':fresh.remove(-5)
    ids=[i for i,z in enumerate(Z) if i not in border|ghost and E_symbolic(z,d) not in K]+fresh
    return ids

def vtag(T,d,special):
    z,V,r=T
    def repr(U):
        H={}
        def record(j):
            if j==special:return 'K'
            if j==d-1:return 'L'
            if j==d:return 'X'
            if j<5:return 'f'+str(j)
            return 'v'+str(H.setdefault(j,len(H)))
        return tuple(map(record,U))
    q=min(repr(V[h:]+V[:h]) for h in range(3)) if z=='triangle_cube' else repr(V)
    return z,q,r

def exact_cut(ds,D,axis,q,side,P):
    n=ds[axis];x,y=(axis-1)%3,axis
    if side=='col':x,y=y,x
    left=ds[(axis-1)%3];right=ds[(axis+1)%3];nz=len(D);F=[]
    if side=='row':
        def focal(vec):
            H={};R={}
            for i,v in dense(vec).items():
                k,j=divmod(i,right)
                if k==q:R[j]=v
                else:H[(k-int(k>q))*right+j]=v
            return H,R
        def direct(vec):
            H={}
            for i,v in dense(vec).items():
                k,j=divmod(i,n)
                if j!=q:H[k*(n-1)+j-int(j>q)]=v
            return H
        s=right
    else:
        def focal(vec):
            H={};R={}
            for i,v in dense(vec).items():
                k,j=divmod(i,n)
                if j==q:R[k]=v
                else:H[k*(n-1)+j-int(j>q)]=v
            return H,R
        def direct(vec):
            H={}
            for i,v in dense(vec).items():
                k,j=divmod(i,right)
                if k!=q:H[(k-int(k>q))*right+j]=v
            return H
        s=left
    assert len(P)==s,(n,s,len(P));
    G=[];B=np.zeros((s,s),dtype=np.int64)
    for i,k in enumerate(P):
        Z,H=focal(D[k][1+y]);G.append(Z)
        for j,c in H.items():B[i,j]=c
    den,I=scaled_inverse(B);T=[]
    for row in I:
        W={}
        for k in np.flatnonzero(row):add(W,G[k],int(row[k]))
        T.append(W)
    n1=n2=0;keep=[];R=[]
    for i,row in enumerate(D):
        v,qx=normalize(direct(row[1+x]));
        if not qx:n1+=1;continue
        H,G=focal(row[1+y]);H={k:v*den for k,v in H.items()}
        for j,w in G.items():add(H,T[j],-w)
        u,qy=normalize(H)
        if not qy:n2+=1;continue
        U=list(row);U[0]*=qx*qy/den;U[x+1]=v;U[y+1]=u;R.append(tuple(U));keep.append(i)
    return R,keep,n1,n2

def run(n,stage,kind,input_file):
    d=n//2;K=labels(d);Z=E_labels(d);ds,D=wire_read(input_file);ids=history_ids(n,stage);assert len(D)==len(ids),(n,len(D),len(ids));
    if kind=='7-flat':
        tag=BASE/'C-FMM-26-seventh-pivot-orbits-n38.json';axis,q,side=0,d-3,'row';special=None
    elif kind=='7-mixed':
        tag=BASE/'C-FMM-26-seventh-pivot-orbits-n40-mixed.json';axis,q,side=1,d+2,'row';special=None
    elif kind=='8-flat':
        tag=BASE/'C-FMM-28-eighth-pivot-orbits-n38-row.json';axis,q,side=0,n-9,'row';special=d-2
    else:raise ValueError((n,stage,kind))
    # Tags from chosen pivot set at one size specialize at arbitrary N.
    raw=json.loads(tag.read_text());selected={as_tuple(x) for x,i in raw['tagged']};P=[]
    for i,j in enumerate(ids):
        key= vtag(Z[j],d,special) if j>=0 else ('fresh',(int((-j-1)//4),),int((-j-1)%4))
        if key in selected:P.append(i)
    T,J,z1,z2=exact_cut(ds,D,axis,q,side,P);V=list(ds);V[axis]-=1;
    if kind=='7-mixed':
        # Preserve the numerical seventh-cut convention: cyclic rotation.
        V=V[1:]+V[:1];T=[(w,b,c,a) for w,a,b,c in T]
    path=BASE/f'{"x".join(map(str,V))}_m{len(T)}_C22_sparse-{kind}_Q.txt.gz';
    if not path.exists():write(path,tuple(V),T)
    out=dict(n=n,kind=kind,input=input_file.name,output=path.name,pivots=[ids[i] for i in P],direct=z1,indirect=z2,rank=len(T));
    (BASE/f'C-FMM-28-sparse-late-{kind}-n{n}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='pivots' else len(v) for k,v in out.items()},flush=True)

if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],sys.argv[3],Path(sys.argv[4]))
