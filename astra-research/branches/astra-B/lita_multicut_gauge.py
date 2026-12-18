"""Trace the even LITA structured circuit through arbitrary checked cuts and reductions."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import gzip,sys,json,math
import numpy as np
from lita_trace_gauge import trace,realize
from lita_structured_circuit import ROOT,c,sparse_eval,compositions
from rectangular_cse import load
import replay as rr

def identity(n):return [{i:F(1)} for i in range(n)]

def cutmaps(S,k,j,side,picks):
    xx,yy=(k-1)%3,k
    if side=='col':xx,yy=yy,xx
    X,Y=S.factors[xx],S.factors[yy]
    if side=='col':X,Y=X.transpose(0,2,1),Y.transpose(0,2,1)
    Id={int(e):i for i,e in enumerate(S.ids)};ids=[Id[k] for k in picks]
    cols=c.independent_columns(Y[ids,j,:]);den,inv=c.scaled_inverse(Y[ids,j,:][:,cols]);B=inv@Y[ids].reshape(len(cols),-1)
    width=Y.shape[2];h=Y.shape[1];assert h==X.shape[2]
    def index(i,p,h,w):return p*h+i if side=='col' else i*w+p
    out=[identity(A.shape[1]*A.shape[2]) for A in S.factors]
    out[xx]=[None]*(X.shape[1]*X.shape[2]);out[yy]=[None]*(h*width)
    for i in range(X.shape[1]):
        for p in range(h):
            v={} if p==j else {index(i,p-int(p>j),X.shape[1],h-1):F(1)}
            out[xx][index(i,p,X.shape[1],h)]=v
    for i in range(h):
        for p in range(width):
            if i==j:
                if p not in cols:v={}
                else:
                    r=B[cols.index(p)];v={}
                    for u in range(h):
                        if u==j:continue
                        for q in range(width):
                            e=int(r[u*width+q])
                            if e:v[index(u-int(u>j),q,h-1,width)]=-F(e,den)
            else:v={index(i-int(i>j),p,h-1,width):F(1)}
            out[yy][index(i,p,h,width)]=v
    assert all(all(x is not None for x in z) for z in out)
    return out,yy

def run(shape):
    dims,r,Fs,w0,src=load(shape)
    with gzip.open(ROOT/'recipes.json.gz','rt') as f:recipe=json.load(f)[src]
    N=recipe['n'];assert N%2==0
    raw=c.read_lita(ROOT/'.local/ref/lita.py');S=c.square(raw,N);A,B=c.basis(N//2)
    pool,T=trace(raw,N);Es=[identity(N*N) for t in range(3)]
    T=[list(row) for row in T]
    for row,rawrow in zip(T,c.square_terms(raw,N),strict=True):
        for t,(d,den) in enumerate(rawrow):
            a,b=row[t];row[t]=(a,b*F(den,math.gcd(*d.values())))
    for step in recipe['steps']:
        if 'cut' in step:
            y,j,side=step['cut'];piv=step['pivots'] if step['square_ids'] else S.ids[step['pivots']].tolist()
            E,x=cutmaps(S,y,j,side,piv);nextS,_=S.cut(y,j,side,piv)
            Es=[[sparse_eval(v.items(),Q) for v in U] for U,Q in zip(Es,E)]
            idmap={int(z):i for i,z in enumerate(S.ids)}
            TT=[]
            # The linear substitution on this one factor has scale w_after / w_before.
            Y=((y-1)%3 if side=='col' else y)
            for k,term in enumerate(nextS.ids):
                i=idmap[int(term)];row=T[i].copy();j0,s0=row[Y];row[Y]=(j0,s0*S.weights[i]/nextS.weights[k]);TT.append(row)
            T=TT;S=nextS
        elif 'reduce' in step:
            # Independent trusted replay verifies the bilinear dependencies; this augments the trace.
            true=rr.reduce_group(S,step);weights=S.weights.copy();factors=[x.copy() for x in S.factors]
            for spec in step['reduce']:
                t,p=spec['factor'],spec['pivot'];rel=dict(spec['relation']);xp=factors[t][p].copy();wp=weights[p]/rel[p];a,s=T[p][t]
                for i,v in rel.items():
                    old=weights[i];X,wt=rr.combine(factors[t][i],old,xp,-wp*v)
                    factors[t][i]=X;weights[i]=wt
                    if wt:
                        j,q=T[i][t];T[i][t]=pool.add(j,q*old/wt,a,-s*wp*v/wt)
                        assert T[i][t][0] is not None
            keep=[i for i,v in enumerate(weights) if v]
            assert all(np.array_equal(F[keep],X) for F,X in zip(factors,true.factors)) and [weights[i] for i in keep]==true.weights
            T=[T[i] for i in keep];S=true
        else:raise ValueError(('unimplemented operation',tuple(step)))
        print('step',S.shape,S.rank,flush=True)
    assert S.shape==dims and S.rank==r and S.weights==w0
    for F0,s in zip(Fs,S.factors):
        assert all(dict(v)=={j:int(q) for j,q in enumerate(x.ravel()) if q} for v,x in zip(F0,s,strict=True))
    M=[];Raw=[]
    for t,(X0,E) in enumerate(zip(Fs,Es)):
        dim=S.factors[t].shape[1]*S.factors[t].shape[2]
        got,R=realize(pool,[row[t] for row in T],compositions(E,A,B),X0,dim,t,N,r);M.append(got);Raw.append(R)
        print('slot',t,[(x['tag'],x['additions'],x['scalars']) for x in got['gauge_options']],flush=True)
    assert all(all(x==1 for x in U) for U in Raw)
    selected=[next(q for q in u['gauge_options'] if q['tag']=='raw') for u in M]
    wc=sum(abs(w/(F(a)*F(b)*F(c)))!=1 for w,a,b,c in zip(w0,*(u['output_gauges'] for u in selected)))
    result=wc+sum(x['additions']+x['scalars'] for x in selected)
    D=dict(format=dims,rank=r,source=src,choices=['raw']*3,best_linear_mix=result,adjusted_weight_count=wc,slots=M)
    Path(f'MULTICUT-GAUGE-{shape}.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
    print({k:v for k,v in D.items() if k!='slots'},flush=True)
if __name__=='__main__':run(sys.argv[1])
