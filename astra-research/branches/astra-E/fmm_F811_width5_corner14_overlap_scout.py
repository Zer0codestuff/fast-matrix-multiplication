#!/usr/bin/env python3
"""Width-5 one-corner border14 target. Two checked rank8 halves, overlap 1 row."""
from itertools import product,combinations
from random import Random
from time import monotonic
import argparse,json
from F757_verify_width6_geometric_upper19 import X8,rowmap
from F769_width8_cross_companion_LAURENT_flip_scout import inv2,pos
import F763_integral_corner_LAURENT_JET_SCOUT as S
import F764_width6_CORNER_AND_WIDTH8_CHAIN_SCOUT as T

def put(F,i,e,x,p):
    x=(F.get((i,e),0)+x)%p
    if x:F[i,e]=x
    else:F.pop((i,e),None)

def transform(X,Pa,Pc,step,amp,p):
    Qa,Qc=inv2(Pa,p),inv2(Pc,p); Y=[]
    for A,B,C in X:
        a={};b={};c={}
        for (i,e),v in A.items():
            r,k=divmod(i,10)
            for j in (1,2):put(a,10*r+j,e*step,v*Qa[pos(j,k)]*pow(amp,e,p),p)
        for (i,e),v in B.items():
            j,k=divmod(i,10)
            for r,s in product((1,2),repeat=2):put(b,10*r+s,e*step,v*Pa[pos(j,r)]*Pc[pos(s,k)]*pow(amp,e,p),p)
        for (i,e),v in C.items():
            r,k=divmod(i,10)
            for j in (1,2):put(c,10*r+j,e*step,v*Qc[pos(k,j)]*pow(amp,e,p),p)
        Y.append([a,b,c])
    return Y

def canon(t,p):
    v=[S.val(f) for f in t]
    if sum(v)>0:return None
    d=sum(v)
    return [S.shifted({(i,e):x for (i,e),x in t[h].items() if e-v[h]<=-d},-v[h]+(d if h==0 else 0)) for h in range(3)]

def masks(X,q,p,sub):
    Fs=[t[q] for t in X]
    fs=Fs+[{(i,0):1} for i in [11,12,21,22,31,32,41,42,51,52]]
    if sub:
        V=[{(i,0):a for (i,e),a in F.items() if e==S.val(F)} for F in Fs]
        for j,k in combinations(V,2):
            for m in (1,-1,2,-2):
                u=j.copy()
                S.add(u,k,m,p)
                if u:fs.append(u)
    seen=set()
    for F in fs:
        u=S.val(F);h=S.shifted(F,-u)
        for t in range(4):
            L={k:v for k,v in h.items() if k[1]<=t}
            z=tuple(sorted(L.items()))
            if z in seen:continue
            seen.add(z)
            f={i:v for (i,e),v in L.items() if e==0}
            if not f or any((f.get(a,0)*f.get(b+1,0)-f.get(a+1,0)*f.get(b,0))%p for a,b in combinations([11,21,31,41,51],2)):continue
            yield L,min(f)

def descend(Y,p,opts):
    n=len(Y)
    for s in (0,1):
        for Z,m in S.eliminations(Y,p,s):
            assert S.brent(Y,p)==S.brent(Z,p)
            yield Z,m
    if not opts:return
    Ts=[T.tensor(z,p) for z in Y]
    for width in (2,3) if n==15 else (2,):
        for js in combinations(range(n),width):
            z=T.rank1(T.sum_tensors([Ts[j] for j in js],p),p)
            if z is None:continue
            Z=[t for j,t in enumerate(Y) if j not in js]+([z] if any(z) else [])
            assert S.brent(Y,p)==S.brent(Z,p)
            yield Z,js

def run(p,cap,offset,sub,costlier):
    X0=[T.mod(F,p) for term in X8 for F in term]
    X=[X0[k:k+3] for k in range(0,len(X0),3)]
    def m(F):return rowmap(F,{1:4,2:5,3:3})
    X2=[[m(a),b,m(c)] for a,b,c in X]
    eye=(1,0,0,1); ex=(0,1,1,0)
    target={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,6) for k,j in product((1,2),repeat=2)}
    Pa=[(0,b,a,0) for a,b in product([1,-1],repeat=2)]
    Pc=[z for z in product((-1,0,1),repeat=4) if (z[0]*z[3]-z[1]*z[2])%p and next(x for x in z if x)!=-1]
    charts=list(product(Pa,Pc,(1,2,3),(1,-1)))
    rng=Random(811)
    rng.shuffle(charts)
    charts[:0]=[(ex,eye,s,c)for s,c in product((1,2,3),(1,-1))]
    total=0;minds=0;states=0;best=17;t0=monotonic()
    for idx,ch in enumerate(charts[offset:offset+cap],offset):
        H=X+transform(X2,*ch,p)
        V=[canon(t,p) for t in H];V=[t for t in V if t]
        assert S.brent(V,p)==target,(ch,S.brent(V,p))
        for q in (0,2):
            for L,i in masks(V,q,p,sub):
                Y=S.crop(V,q,L,i,p);Y=[canon(t,p) for t in Y]
                assert None not in Y
                # Check the literal rank-one leading mask, not just equivalence to its taped coordinates.
                expected={}
                for (a,b,c,e),coef in target.items():
                    k=(a,b,c)[q]
                    for j,cc in ([(k,1)] if k!=i else [(j,-x*pow(L[i,0],-1,p)%p) for (j,m),x in L.items() if m==0 and j!=i]):
                        row=[a,b,c,e];row[q]=j;row=tuple(row)
                        expected[row]=(expected.get(row,0)+coef*cc)%p
                expected={k:v for k,v in expected.items() if v}
                assert len(expected)>=18
                assert S.brent(Y,p)==expected,(q,L,i,expected,S.brent(Y,p))
                total+=1
                if len(Y)<best:
                    best=len(Y); print(json.dumps(dict(idx=idx,total=total,best=best,loc='mask',sec=monotonic()-t0,mask=str((q,i,L)),chart=ch)),flush=True)
                def win(Z,mm):
                    out=dict(idx=idx,total=total,best=len(Z),loc=str(mm),chart=ch,mask=str((q,i,L)),
                         tape=[[[a,e,v] for (a,e),v in sorted(f.items())] for t in Z for f in t],
                         target=[[a,b,c,e,v] for (a,b,c,e),v in sorted(expected.items())])
                    print(json.dumps(out),flush=True)
                    return out
                if len(Y)<=14:return win(Y,[])
                for Z,m in descend(Y,p,costlier):
                    states+=1
                    if len(Z)<best:
                        best=len(Z);print(json.dumps(dict(idx=idx,total=total,best=best,loc=str(m),sec=monotonic()-t0,mask=str((q,i,L)),chart=ch)),flush=True)
                    if len(Z)<=14:return win(Z,[m])
                    if len(Z)==15:
                        minds+=1
                        for U,mm in descend(Z,p,True):
                            if len(U)<=14:return win(U,[m,mm])
        if (idx-offset+1)%5==0:print(json.dumps(dict(idx=idx,total=total,best=best,states=states,minds=minds,sec=monotonic()-t0)),flush=True)
    return dict(result=None,p=p,total=total,best=best,states=states,minds=minds,sec=monotonic()-t0)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('p',type=int);parser.add_argument('cap',type=int);parser.add_argument('--offset',type=int,default=0)
    parser.add_argument('--sub',action='store_true');parser.add_argument('--pairs',action='store_true')
    a=parser.parse_args()
    print(json.dumps(run(a.p,a.cap,a.offset,a.sub,a.pairs)),flush=True)
