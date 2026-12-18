"""Transport the exact boundary bridge through additional pinned LITA recipe steps."""
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
import gzip,json,sys
import numpy as np
from lita_multi_cut import square,ref
from lita_exact_block_rank import normalize,dense,BASE,OLD
from lita_triangle_bridge import try_bridge,tensor,null,add
from construct import Scheme,independent_columns,scaled_inverse,magnitude,I64_MAX
from replay import reduce_group,check_relation,combine

def patch(S,ids):
    ind={int(j):i for i,j in enumerate(S.ids)}
    if not all(j in ind for j in ids):return None
    V=[]
    for i in [ind[j] for j in ids]:
        w=S.weights[i];Z=[]
        for ax in [2,0,1]:
            v=S.factors[ax][i].ravel();y,q=normalize({int(k):int(v[k]) for k in np.flatnonzero(v)});w*=q;Z.append(y)
        V.append((w,*Z))
    Y=try_bridge(V[:2],V[2:4],V[4:],Counter())
    if not Y:return None
    assert tensor(V)==tensor(Y)
    W=[(w,b,c,a) for w,a,b,c in Y];keep=[i for i,j in enumerate(S.ids) if j not in ids];Z=[]
    for j in range(3):
        u=S.factors[j];s=u.shape[1:];pad=np.zeros((len(W),int(np.prod(s))),dtype=np.int64)
        for k,r in enumerate(W):
            for i,v in dense(r[1+j]).items():pad[k,i]=v
        Z.append(np.concatenate([u[keep],pad.reshape(len(W),*s)]))
    return Scheme(Z,[S.weights[i] for i in keep]+[w[0] for w in W],np.r_[S.ids[keep],[-4,-3,-2,-1]])

def dense_outer(X,Y):
    n=Y.size;D={}
    for i in np.flatnonzero(X.ravel()):
        for j in np.flatnonzero(Y.ravel()):D[int(i)*n+int(j)]=int(X.ravel()[i])*int(Y.ravel()[j])
    return D

def one(S,j,q,terms):
    check_relation(S.factors[j-2],S.factors[j-1],terms)
    W=S.weights.copy();F=list(S.factors);X=F[j]=F[j].copy()
    u,w=X[q].copy(),W[q]/terms[q]
    for i,co in terms.items():X[i],W[i]=combine(X[i],W[i],u,-w*co)
    assert not W[q]
    return Scheme(F,W,S.ids)

def shrink(S):
    K=np.array([bool(w) for w in S.weights]);return Scheme([a[K] for a in S.factors],[w for w in S.weights if w],S.ids[K])

def move_cut(S,P,ax,q,side,pivs):
    # Apply the same gauge selected in the reference, even if a named pivot term is not in P.
    x,y=(ax-1)%3,ax
    if side=='col':x,y=y,x
    X,Y=(P.factors[x],P.factors[y]);RY=S.factors[y]
    if side=='col':X=X.transpose(0,2,1);Y=Y.transpose(0,2,1);RY=RY.transpose(0,2,1)
    leave=np.arange(Y.shape[1])!=q;b=Y[:,q,:];rb=RY[:,q,:];
    rid={int(i):j for j,i in enumerate(S.ids)};r=[rid[i] for i in pivs];cols=independent_columns(rb[r]);den,V=scaled_inverse(rb[r][:,cols]);
    rf=RY.reshape(S.rank,-1);yf=Y.reshape(P.rank,-1)
    assert len(V)*magnitude(V)*magnitude(rf[r])<=I64_MAX
    T=V@rf[r];assert den*magnitude(yf)+len(V)*magnitude(b)*magnitude(T)<=I64_MAX
    H=(den*yf-b[:,cols]@T).reshape(Y.shape);assert not H[:,q,cols].any()
    H=H[:,leave,:];Dx=X[:,:,leave];K=Dx.any(axis=(1,2))&H.any(axis=(1,2));O=[f[K] if i not in (x,y) else None for i,f in enumerate(P.factors)]
    O[x]=Dx[K];O[y]=H[K];
    if side=='col':O[x]=O[x].transpose(0,2,1);O[y]=O[y].transpose(0,2,1)
    g=np.gcd.reduce(O[y],axis=(1,2));O[y]//=g[:,None,None]
    W=[w*Fraction(int(v),den) for w,v in zip([w for w,u in zip(P.weights,K) if u],g)]
    return Scheme(O,W,P.ids[K])

def move(S,P,step):
    if 'cut' in step:
        q=step['pivots'] if step.get('square_ids') else S.ids[step['pivots']].tolist()
        if P is not None:P=move_cut(S,P,*step['cut'],q)
        return S.cut(*step['cut'],q)[0],P
    if 'reduce' in step:
        if P is None:return reduce_group(S,step),None
        p={int(j):i for i,j in enumerate(P.ids)};S0=S
        for r in step['reduce']:
            j=r['factor'];rel=dict(r['relation']);af,bf=S.factors[j-2],S.factors[j-1]
            miss=[i for i in rel if S.ids[i] not in p or not P.weights[p[S.ids[i]]]]
            add_rel={p[S.ids[i]]:v for i,v in rel.items() if i not in miss}
            if miss:
                W={}
                for i in miss:add(W,dense_outer(af[i],bf[i]),rel[i])
                choices=[i for i,q in enumerate(P.ids) if q<0 and P.weights[i]]
                PA,PB=P.factors[j-2],P.factors[j-1]
                rels=null([dense_outer(PA[i],PB[i]) for i in choices]+[W]);v=next((v for v in rels if v[-1]),None)
                if v is None:
                    print('untransportable relation',j,int(S.ids[r['pivot']]),[int(S.ids[i]) for i in miss],flush=True)
                    return reduce_group(S0,step),None
                for i,g in zip(choices,v):
                    if g:add_rel[i]=-g/v[-1]
                print('transported relation',j,int(S.ids[r['pivot']]),[int(S.ids[i]) for i in miss],flush=True)
            if not add_rel: return reduce_group(S0,step),None
            q=p.get(int(S.ids[r['pivot']]),-1)
            if q not in add_rel:q=next(iter(add_rel))
            den=__import__('math').lcm(*(Fraction(t).denominator for t in add_rel.values()))
            add_rel={i:int(v*den) for i,v in add_rel.items()}
            S=one(S,j,r['pivot'],rel);P=one(P,j,q,add_rel)
        S=shrink(S);P=shrink(P);assert S.rank==step['rank'];return S,P
    if step.get('transpose'):
        def tr(X):
            a,b,c=X.factors;return Scheme([v.transpose(0,2,1) for v in (a,c,b)],X.weights,X.ids)
        return tr(S),None if P is None else tr(P)
    assert False

def run(obj,start):
    n=obj['n'];d=n//2;off=16*comb(d+1,3)+12*d*(d-1)-6+52;ids=[off+j for j in [14,16,15,23,0]]
    S=square(ref,n);Q=None;log=[]
    for i,step in enumerate(obj['steps']):
        S,Q=move(S,Q,step)
        if i+1==start:Q=patch(S,ids)
        log.append(dict(step=i+1,old=S.rank,patch=None if Q is None else Q.rank,originals_still_live=sum(j in S.ids for j in ids)))
        if i+1>=start and Q is None:break
    if Q is not None:
        assert S.rank==obj['rank']
        if Q.rank<S.rank:
            out=BASE/('x'.join(map(str,Q.shape))+f'_m{Q.rank}_transport_bridge_Q.txt.gz');
            if not out.exists():Q.write(out)
            print('candidate',out.name,flush=True)
    return dict(shape=obj['shape'],start=start,log=log)

if __name__=='__main__':
    recipes=json.load(gzip.open(OLD/'recipes.json.gz','rt'));Z=[]
    for f in sys.argv[1:]:
        result=run(recipes[f],2);print(result,flush=True);Z.append(result)
    with (BASE/('C-FMM-22-transport-linear-span-'+str(len(Z))+'.json')).open('x') as out:json.dump(Z,out,indent=2);out.write('\n')
