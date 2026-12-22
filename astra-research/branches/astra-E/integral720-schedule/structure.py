#!/usr/bin/env python3
"""Block bank and exact row-difference forests for linear circuit synthesis."""
from build import *
from collections import Counter
import argparse

def gcdrow(v):
    c=math.gcd(*v.values())
    if c and next(iter(v.values()))<0:c=-c
    return (tuple((i,k//c)for i,k in v.items()),c) if c else ((),0)

def split_bank(R,r,q,delta=True,mode=2):
    n=16*r*q
    groups=[[]for _ in range(16)];ix=[{}for _ in range(16)]
    targets=[]
    for vec in R:
        W=vec.reshape(4,r,4,q).transpose(0,2,1,3).reshape(16,r*q)
        target=[]
        for j,w in enumerate(W):
            key,sc=gcdrow(rows([w])[0]);key=tuple(key)
            if not key:continue
            if key not in ix[j]:
                ix[j][key]=len(groups[j]);groups[j].append(dict(key))
            target.append((j,ix[j][key],sc))
        targets.append(target)
    axes=[[ (r*i+u)*4*q+q*j+v for u,v in itertools.product(range(r),range(q))]for i,j in itertools.product(range(4),repeat=2)]
    T=Tape(n);fake=[]
    for a,G in zip(axes,groups):
        if not G:fake.append([]);continue
        L=cse(G,len(a),mode,2,normalize=2)
        W=[0]+[i+1 for i in a]
        def x(u):return W[abs(u)] if u>=0 else -W[-u]
        for j,k in L['gates']:W.append(T.add(x(j),x(k)))
        fake.append([x(w)for w in L['outputs']])
    I=[];w=0
    for G in groups:I.append(w);w+=len(G)
    a=T.prune(sum(fake,[]))
    S=[{I[j]+i:c for j,i,c in v}for v in targets]
    if delta: b=forest(S,w,score='sparse',treat_ones=True)
    else:b=cse(S,w,mode,2,normalize=2)
    return multiply_tapes(a,b),[len(a['gates']),len(b['gates'])]

def forest(R,n,score='sparse',treat_ones=False,cal=.0,orientation=True):
    # A minimum rooted forest in the projective row graph. Edge cost is an
    # estimate; each residual is independently synthesized together. Edges
    # are allowed to cancel arbitrary coordinates of whole target vectors.
    pool=[]; ix={}; out=[]
    for row in R:
        v,c=gcdrow(dict(sorted(row.items())))
        if not v:out.append((-1,0));continue
        if v not in ix:ix[v]=len(pool);pool.append(dict(v))
        out.append((ix[v],c))
    m=len(pool)
    D=np.zeros((m,n),dtype=np.int16)
    for i,r in enumerate(pool):
        for j,c in r.items():
            assert -4000<c<4000
            D[i,j]=c
    def costs(v):
        a=np.abs(v)
        if score=='sparse':return (a>0).sum(axis=-1)+1.2*(a>1).sum(axis=-1)+0.4*(a>3).sum(axis=-1)
        if score=='strong':return (a>0).sum(axis=-1)+2.0*(a>1).sum(axis=-1)+0.7*(a>3).sum(axis=-1)
        if score=='plain':return (a>0).sum(axis=-1)
        return (a>0).sum(axis=-1)+0.35*(a>1).sum(axis=-1)
    diag=costs(D)-1; root=diag.copy()
    # direct normalized rows may be unit wires and therefore cost zero
    parent=np.full(m,-1,dtype=np.int32);sgn=np.full(m,1,dtype=np.int32)
    order=[]
    for j in range(m):
        p=int(diag.argmin());order.append(p);diag[p]=1e20
        p1=costs(D-D[p])
        p2=costs(D+D[p])if orientation else np.full(m,1e20)
        E=np.minimum(p1,p2)
        C=E+(cal*(root[p]>root))
        test=(C<diag);test[order]=False
        diag[test]=C[test];parent[test]=p;sgn[test]=np.where(p1[test]<=p2[test],1,-1)
    diffs=[]
    for j in range(m):
        q=parent[j]
        diffs.append(D[j].astype(int) if q<0 else D[j].astype(int)-int(sgn[j])*D[q])
    L=cse(rows(diffs),n,2,2,normalize=2)
    T=Tape(n);X=[0]+list(range(1,n+1))
    def conv(w):return X[abs(w)] if w>=0 else -X[-w]
    for a,b in L['gates']:X.append(T.add(conv(a),conv(b)))
    P=[0]*m
    for i in order:
        q=parent[i];x=conv(L['outputs'][i])
        P[i]=x if q<0 else T.add(x,int(sgn[i])*P[q])
    result=T.prune([0 if j<0 else T.times(P[j],c) for j,c in out])
    validate(result,R)
    return result

def logical_cache(t,leg,cands,params,path='structural'):
    fn=HERE/f'{path}-{t}-leg{leg}.json'
    if fn.exists():
        z=json.loads(fn.read_text());cands.append((len(z['gates']),z,['cache']))
    x=min(cands,key=lambda x:x[0]);fn.write_text(json.dumps(x[1],separators=(',',':'))+'\n')
    print(t,leg,'standings',[(n,p)for n,_,p in cands],flush=True)
    return x[1],x[0]

def main():
    arg=argparse.ArgumentParser();arg.add_argument('rank',type=int);arg.add_argument('--leg',type=int,default=-1);arg.add_argument('--only',default='all');opts=arg.parse_args()
    t=opts.rank;A=load(t);P=local_source_720() if t==720 else partition735(A)
    if P: factor_validate(P,A)
    out={}
    for i,(V,n,(r,q)) in enumerate(zip(A,SIZE,BLOCKS)):
        if opts.leg not in (-1,i):continue
        C=rows(V);Q=transpose_rows(C,n);want=Q if i==2 else C
        cands=[]
        def add(T,msg):
            validate(T,want);cands.append((len(T['gates']),T,msg));print(t,i,len(T['gates']),msg,flush=True)
        for tag in ('flat','local-bases'):
            f=HERE/f'{tag}-{t}.json'
            if f.exists():add(json.loads(f.read_text())['stages'][i],[tag])
        if opts.only in ('all','tree'):
            for z in ('plain','sparse','strong'):
                for direction in ('forward','transpose'):
                    U=forest(C if direction=='forward'else Q,n if direction=='forward'else t,score=z)
                    if (i==2)==(direction=='forward'):U=reverse(U)
                    add(U,['row forest',z,direction])
        if opts.only in ('all','bank'):
            for delta in (False,True):
                T,nb=split_bank(V,r,q,delta)
                add(reverse(T) if i==2 else T,['physical block banks',delta,*nb])
        if P and opts.only in ('all','basis'):
            for pen,lw,jump in [(0,0,1),(1,0.2,1),(1,1,1),(1,2,1),(1,4,1),(0.4,1,1),(2,1,2),(1,2,2)]:
                E=P[i] if not pen else [basis(W,Q,pen,lw,jump)[:2]for W,Q in P[i]]
                X,Y=prepare(E);D0=np.array([[row.get(j,0)for j in range(n)]for row in X],dtype=np.int64)
                # Body remains in exact per-slot coordinates.
                Y=cse(Y,len(X),2,2,normalize=2)
                for k in ('block','forest','trans'):
                    if k=='block':T,_=split_bank(D0,r,q,False)
                    elif k=='forest':T=forest(X,n)
                    else:T=reverse(forest(transpose_rows(X,n),len(X)))
                    T=multiply_tapes(T,Y)
                    add(reverse(T)if i==2 else T,['local basis',pen,lw,jump,k])
        T,cost=logical_cache(t,i,cands,opts);out[i]=T
    if len(out)==3:save(t,[out[i] for i in range(3)],dict(name='structural'))
if __name__=='__main__':main()
