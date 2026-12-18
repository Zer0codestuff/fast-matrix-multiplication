"""Preserve every mandatory boundary identity while repairing simultaneous LITA pivots."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import math,sys,json
import numpy as np
from lita_multi_cut import square,ref,choose,P,magnitude,scaled_inverse,I64_MAX
from lita_triangle_bridge import try_bridge,tensor
from lita_exact_block_rank import normalize,write,compress,BASE

def sid(n,R,side):
    d=n//2;off=16*math.comb(d+1,3)
    must=[];optional=[]
    for i,j in combinations(range(d),2):
        for a,b in [(i,j),(j,i)]:
            if side==0:
                if a in R or (a==0 and b in R):must.append(off)
                if a in R:optional.append(off+4)
            else:
                if b in R:must.append(off+2);optional.append(off+5)
                if a in R and b==0:must.append(off+7)
            off+=6 if (a,b)==(0,1) else 12
    must.extend(off+26*r+(12 if side==0 else 13) for r in R)
    return must,optional,off

def transform(S,n,R,side):
    d=n//2;F0=S.factors[0] if side==0 else S.factors[2].transpose(0,2,1)
    r0=(d if side==0 else 0);free=[r0+r for r in R]
    leave=[i for i in range(n) if i not in R and i-d not in R]
    A=F0[:,leave,:].reshape(S.rank,-1);K=F0[:,free,:].reshape(S.rank,-1)
    must,opt,off=sid(n,R,side);T=np.concatenate([K,A],axis=1);I=list(range(K.shape[1]));
    basis,j,x=choose(T,I,must+opt,np.ones(S.rank,dtype=bool),'greedy')
    den,V=scaled_inverse(K[basis]);assert len(V)*magnitude(V)*magnitude(A[basis])<=I64_MAX
    Y=V@A[basis];assert den*magnitude(A)+len(Y)*magnitude(K)*magnitude(Y)<=I64_MAX
    W=den*A-K@Y
    assert not W[must].any(), (n,side,np.flatnonzero(W[must].any(axis=1)))
    if side:W=W.reshape(S.rank,n-2*len(R),n).transpose(0,2,1).reshape(S.rank,-1)
    return W,den,basis,off

def run(n,k):
    d=n//2;marks=list(range(2,2+k));assert marks[-1]<d-1
    S=square(ref,n);A,a,P1,off=transform(S,n,marks,0);C,b,P2,_=transform(S,n,marks,2)
    ids=np.flatnonzero(A.any(axis=1)&C.any(axis=1));D=[];Q={}
    for i in ids:
        w=S.weights[i]/(a*b);G=[]
        for X in (A[i],S.factors[1][i].ravel(),C[i]):
            z,s=normalize({int(k):int(X[k]) for k in np.flatnonzero(X)});G.append(z);w*=s
        q=(w,*G);D.append(q);Q[int(i)]=q
    raw=len(D);done=[];new=[];dead=set();spares=[]
    for r in marks:
        marks0=[off+26*r+j for j in [14,16,15,23,0]]
        if not all(j in Q for j in marks0):continue
        V=[(Q[j][0],Q[j][3],Q[j][1],Q[j][2]) for j in marks0]
        Y=try_bridge(V[:2],V[2:4],V[4:],Counter());
        if Y:
            dead.update(marks0);done.append(r);new.extend((w,b,c,a) for w,a,b,c in Y)
    E=[Q[int(i)] for i in ids if i not in dead]+new
    E,ds=compress(E);shape=(n-2*k,n,n)
    print(n,k,raw,done,len(E),flush=True)
    fn=BASE/f'{n-2*k}x{n}x{n}_m{len(E)}_multi_vertex_bridge_Q.txt.gz';
    if not fn.exists():write(fn,shape,E)
    return dict(n=n,k=k,ranks=[S.rank,raw,raw-len(done),len(E)],bridged_sites=done,output=fn.name,pivot_gauges=[P1,P2],coalescence=ds)

if __name__=='__main__':
    k=int(sys.argv[1]);D=[run(int(n),k) for n in sys.argv[2:]]
    with (P/('C-FMM-21-multivertex-'+'-'.join(sys.argv[1:])+'.json')).open('x') as out:json.dump(D,out,indent=2);out.write('\n')
