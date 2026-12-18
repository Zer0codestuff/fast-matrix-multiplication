"""Exactly instantiate the symbolic sixth partial cut using the original factors."""
from fractions import Fraction
from pathlib import Path
import json,sys
import numpy as np
from five_cut_transport import HERE,get_seed,labels,symbolic,construct_prefix,cut_recipe,construct as con


def as_tuple(x):return tuple(map(as_tuple,x)) if isinstance(x,list) else x


def partial_cut(w,axis,coord,mode,pivots,cols):
    x,y=(axis-1)%3,axis
    if mode=='col':x,y=y,x
    X,Y=w.factors[x],w.factors[y]
    if mode=='col':X,Y=X.transpose(0,2,1),Y.transpose(0,2,1)
    leave=np.arange(Y.shape[1])!=coord
    direct=X[:,:,leave];b=Y[:,coord,:];ps={int(k):i for i,k in enumerate(w.ids)};p=[ps[j] for j in pivots]
    den, inv=con.scaled_inverse(b[p][:,cols]);Y0=Y[:,leave,:];flat=Y0.reshape(w.rank,-1)
    limit=len(p)*con.magnitude(inv)*con.magnitude(flat[p]);assert limit<=con.I64_MAX
    E=inv@flat[p];lim=den*con.magnitude(flat)+len(p)*con.magnitude(b[:,cols])*con.magnitude(E);assert lim<=con.I64_MAX
    Z=(den*flat-b[:,cols]@E).reshape(Y0.shape);assert not Z[p].any()
    keep=np.any(direct,axis=(1,2))&np.any(Z,axis=(1,2));f=[v[keep] if i not in (x,y) else None for i,v in enumerate(w.factors)]
    f[x],f[y]=direct[keep],Z[keep]
    if mode=='col':f[x],f[y]=f[x].transpose(0,2,1),f[y].transpose(0,2,1)
    div=np.gcd.reduce(f[y],axis=(1,2));f[y]//=div[:,None,None]
    weights=[w.weights[i]*Fraction(int(g),den) for i,g in zip(np.flatnonzero(keep),div)]
    return con.Scheme(f,weights,w.ids[keep])


def instantiate(d,T,d0):
    S,_=get_seed();C=cut_recipe(d,S);w=construct_prefix(d,C)
    L=labels(d);tags={as_tuple(q) for q in T['pivot_tags']};chosen=[i for i in map(int,w.ids) if symbolic(L[i],d) in tags]
    axis,_,mode=T['cut'];yrole=(axis+1)%3 if mode=='row' else (axis-1)%3
    R=[list(range(2*d)) for _ in range(3)]
    for k in C:
        a,b,_=k['cut'];R[a].pop(b)
    def move(n):
        a,b=divmod(n,d0);assert b<5 or b==d0-1
        return a*d+(d-1 if b==d0-1 else b)
    coords=move(T['original']);i=R[axis].index(coords)
    j=[R[yrole].index(move(u)) for u in T['fixed_col_original']];j+= [i for i,u in enumerate(R[yrole]) if u//d in T['ordinary_colours'] and 5<=u%d<d-1]
    assert len(chosen)==len(j)
    out=partial_cut(w,axis,i,mode,chosen,j)
    return out,dict(n=2*d,steps=C+[dict(partial_cut=[axis,i,mode],pivots=chosen,cols=j,square_ids=True)],shape=list(out.shape),rank=out.rank)


def main(dd,k):
    obj=json.load(open(HERE/'six-cut-partial-scout-d9.json'));w,r=instantiate(dd,obj['results'][k],obj['d']);base='x'.join(map(str,w.shape))+f'_m{w.rank}_Q_partial_cut'
    (HERE/(base+'.recipe.json')).write_text(json.dumps(r,indent=2));w.write(HERE/(base+'.txt.gz'));print(base,flush=True)

if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 0)
