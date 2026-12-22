#!/usr/bin/env python3
"""Exact paired-rank-one crop flags with any physical integer split, not merely block support."""
from compare import *
from math import gcd
from collections import Counter

def primitive(v):
    den=gcd(*map(int,v))
    if not den:return None
    if next(x for x in v if x)<0:den=-den
    return tuple(int(k)//den for k in v)

def projective_rays(A):
    # Collect only true rank-one rows-by-columns with at least one entry.
    rays={}
    for i,W in enumerate(A):
        j=next((k for k in range(W.shape[1])if W[:,k].any()),None)
        if j is None:continue
        p=primitive(W[:,j])
        k=next(k for k,a in enumerate(p)if a)
        if not np.array_equal(W*p[k],np.outer(p,W[k,:])):continue
        rays[p]=rays.get(p,0)|(1<<i)
    return rays

def euclid(a,b):
    if b==0:return abs(a), (1 if a>=0 else -1),0
    d,u,v=euclid(b,a%b)
    return d,v,u-(a//b)*v

def keep(p,q):
    p=np.asarray(p,dtype=np.int64);q=np.asarray(q,dtype=np.int64)
    assert abs(p@q)==1
    q=q if p@q==1 else -q
    h=p.copy();n=len(h);I=np.eye(n,dtype=np.int64);G=I.copy();H=I.copy()
    for j in range(1,n):
        if not h[j]:continue
        a,b=map(int,(h[0],h[j]));a0,u,v=euclid(a,b)
        assert a0 and u*a+v*b==a0
        T=np.array([[u,v],[-b//a0,a//a0]],dtype=np.int64)
        U=np.array([[a//a0,-v],[b//a0,u]],dtype=np.int64)
        G[[0,j],:]=T@G[[0,j],:];H[:,[0,j]]=H[:,[0,j]]@U
        h[[0,j]]=T@h[[0,j]]
    if h[0]<0:G[0,:]*=-1;H[:,0]*=-1;h[0]*=-1
    assert h[0]==1 and np.array_equal(G@H,I)
    v=q@H
    assert v[0]==1
    H[:,1:]-=np.outer(H[:,0],v[1:])
    G[0,:]=q
    assert np.array_equal(G@H,I) and np.array_equal(H[:,0],p)
    return G[1:,:],H[:,1:]

def bez(q):
    v=[0]*len(q);a=0
    for j,b in enumerate(q):
        if not b:continue
        a,u,w=euclid(a,b);v=[x*u for x in v];v[j]=w
    assert a==1 and sum(a*b for a,b in zip(v,q))==1
    return tuple(v)

def axes(X,a):
    U,V,W=X
    return ((W,U),(U.transpose(0,2,1),V),(V.transpose(0,2,1),W.transpose(0,2,1)))[a]

def all_flags(X,a,limit=None):
    k,h=axes(X,a);left=projective_rays(k);right=projective_rays(h)
    choices={}
    for p,b in left.items():
        for q,c in right.items():
            if abs(sum(x*y for x,y in zip(p,q)))!=1:continue
            val=b|c
            sign=(p,q)
            if val not in choices:choices[val]=sign
    for p,b in left.items():
        q=bez(p);i=b|right.get(primitive(q),0)
        if i not in choices:choices[i]=p,q
    for q,c in right.items():
        p=bez(q);i=c|left.get(primitive(p),0)
        if i not in choices:choices[i]=p,q
    if not choices:choices[0]=(tuple(int(i==0)for i in range(k.shape[1])),)*2
    P=[(b.bit_count(),p,q,b)for b,(p,q)in choices.items()]
    P.sort(key=lambda t:(-t[0],sum(map(abs,t[1]))+sum(map(abs,t[2])),t[1],t[2]))
    return P if limit is None else P[:limit], [len(left),len(right),len(choices)]

def crop(X,a,p,q):
    L,R=keep(p,q);A,B,C=X
    if a==0:return [R.T@A,B,L@C]
    if a==1:return [A@L.T,R.T@B,C]
    return [A,B@L.T,C@R]
def score(reduced):
    return sum(int(np.count_nonzero(a))for a in reduced)
def main():
    maximum=int(sys.argv[1])if len(sys.argv)>1 else 4
    cap=4*maximum;data=load();C,K=prior(cap,data,[((8,8,8),336,'D1047'),((8,12,12),720,'D1071')])
    menu=leaves(data,maximum,2);out={};rows=[]
    for s in itertools.combinations_with_replacement(range(1,maximum+1),3):
        if min(s)<2:continue
        for label,I,shape in menu.get(s,[]):
            for t in sorted(set(itertools.permutations(s))):
                d=tuple(4*x for x in t);base=C[tuple(sorted(d))]
                if len(I[0])*48>1.045*base+4:continue
                V=orient(I,shape,t)
                for typ in [(0,0,0),(0,1,0),(2,0,2),(1,0,1)]:
                    A=expanded(t,V,typ)
                    m=len(A[0])
                    for j in range(3):
                        W,stat=all_flags(A,j)
                        w=list(d);w[j]-=1;k=tuple(sorted(w))
                        drops,p,q,b=W[0]
                        # Never skip complete one-axis optimum. Also check the first
                        # dozen independent representatives for exact dyad merges.
                        ans=m-drops;desc=(p,q)
                        assert count(crop(A,j,p,q))==ans
                        for z,u,v,b in W[:12]:
                            if m-z>max(C[k]+12,ans+5):continue
                            f=crop(A,j,u,v)
                            g=compress(f);r=len(g[0])
                            if r<ans:ans=r;desc=u,v
                        spec=dict(inner=t,source=label,styles=typ,shape=w,rank=ans,outer=d,operations=[[j,*desc]],stats=stat,
                                  zero_only=m-drops,prior=C[k],prior_provenance=K[k])
                        if k not in out or ans<out[k]['rank']:
                            out[k]=spec
                            if ans<C[k]:print('STRICT',spec,flush=True)
                        rows.append(spec)
                    print('done',s,label,typ,t,len(rows),flush=True)
    rep=dict(catalogue_sha256=sh(CAT),outer_sha256=SH,scope='complete zero-only one-axis primitive split enumeration on measured sources (integer pairing ±1); finite first 12 candidate extra pair merges',champions=out if False else [[k,v]for k,v in sorted(out.items())],rows=rows)
    p=HERE/f'paired-cap{cap}.json';p.write_text(json.dumps(rep,separators=(',',':'))+'\n')
    print(p,sh(p),len(rows),sum(x['rank']<x['prior']for x in out.values()),flush=True)
if __name__=='__main__':main()
