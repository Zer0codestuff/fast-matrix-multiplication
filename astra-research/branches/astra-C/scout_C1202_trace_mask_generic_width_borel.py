#!/usr/bin/env python3
"""General-width trace-cut Borel relaxed envelopes and weight-block joint test."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
import argparse,json,time
from pathlib import Path
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from verify_C1201_trace_mask_weight_block_acceleration import weights,precalc

class Model(C.Model):
 def __init__(self,F,t,r):
    self.F=F;self.negative=False;self.t=t;self.r=r
    A=list(product(range(2),repeat=2));delete=(1,1)
    B=[(k,j) for k,j in product(range(2),range(t)) if (k,j)!=delete];D=list(product(range(2),range(t)))
    self.A=A;self.B=B;self.C=D;self.dims=[4,2*t-1,2*t];self.triples=list(product(*[range(x) for x in self.dims]));self.rr=[(0,1),(2,3)]+[(j+2,j+3) for j in range(2,t-1)]
    self.N=t+2;e=[[int(i==j) for i in range(self.N)] for j in range(self.N)]
    sub=lambda x,y:tuple(a-b for a,b in zip(x,y))
    self.W=[[sub(e[k+2],e[i]) for i,k in A],[sub(e[j+2],e[k+2]) for k,j in B],[sub(e[i],e[j+2]) for i,j in D]]
    self.T=[(A.index((i,k)),B.index((k,j) if (k,j)!=delete else (0,0)),D.index((i,j)),1 if (k,j)!=delete else -1) for i,k,j in product(range(2),range(2),range(t))]
    for g in range(len(self.rr)):
        z=defaultdict(int)
        for *q,c in self.T:
            assert all(not sum(self.W[m][q[m]][i] for m in range(3)) for i in range(self.N))
            for m in range(3):
                for j,u in self.act(m,g,q[m]).items():p=q.copy();p[m]=j;z[tuple(p)]+=c*u
        assert not any(F.r(v) for v in z.values()),(g,z)
    X=np.zeros(self.dims,dtype=object)
    for i,j,k,w in self.T:X[i,j,k]+=w
    self.native=[X]
 def act(self,m,g,i):
    if g<2:return super().act(m,g,i)
    v,w=(x-2 for x in self.rr[g]);
    if m==0:return {}
    if m==1:
        k,j=self.B[i];return {self.B.index((k,v)):1} if j==w else {}
    k,j=self.C[i];return {self.C.index((k,w)):-1} if j==v else {}
 def weight(self,q):return tuple(sum(self.W[i][q[i]][j] for i in range(3)) for j in range(self.N))
 def frames(self,m,n):
    s=3-m-n;F=self.F;d=self.dims;P=list(product(range(d[m]),range(d[n])));J={z:i for i,z in enumerate(P)}
    b=[[sum(q[-1] for q in self.T if q[m]==i and q[n]==j and q[s]==v) for i,j in P] for v in range(d[s])]
    R,ps=F.red(b);assert len(R)==d[s];fs=sorted(set(range(len(P)))-set(ps));
    def pr(x):return [F.r(x[j]-sum(x[k]*R[i][j] for i,k in enumerate(ps))) for j in fs]
    def lift(v):
        x=[0]*len(P)
        for j,k in enumerate(fs):x[k]=v[j]
        return x
    V=[];ww={}
    for h,v in enumerate(fs):
        a,b=P[v];w=tuple(x+y for x,y in zip(self.W[m][a],self.W[n][b]));V.append(w);ww.setdefault(w,[]).append(h)
    E=[]
    for g in range(len(self.rr)):
        z=[]
        for r in fs:
            a,b=P[r];v=[0]*len(P)
            for k,c in self.act(m,g,a).items():v[J[k,b]]+=c
            for k,c in self.act(n,g,b).items():v[J[a,k]]+=c
            z.append(pr(v))
        E.append(z)
    return R,fs,V,ww,E,lift
 def envelopes(self,m,n):
    F=self.F;R,fs,V,ws,E,lift=self.frames(m,n);ordered=sorted(ws,key=lambda w:sum(j*x for j,x in enumerate(w)));q=len(fs);B=self.r-len(R)
    ordered=tuple(ordered);wi={w:i for i,w in enumerate(ordered)};root=[]
    for w in ordered:
        vv=[]
        for g,(i,j) in enumerate(self.rr):
            ww=list(w);ww[i]+=1;ww[j]-=1;ww=tuple(ww)
            if ww in ws:vv.append((g,ww))
        root.append(tuple(vv))
    @lru_cache(maxsize=None)
    def allow(w,G):
        inds=ws[w];C=[]
        for (i,u),L in zip(root[wi[w]],G):
            for x in F.null(L,len(ws[u])):
                C.append([F.r(sum(a*E[i][j][idx] for a,idx in zip(x,ws[u]))) for j in inds])
        return tuple(tuple(v) for v in F.null(C,len(inds)))
    out=[];ss={};D={};Z=[]
    def rec(j,left,ex):
        if left==0:
            out.append(dict(alloc=D.copy(),basis=R+Z.copy(),exact=ex));return
        if j==len(ordered):return
        w=ordered[j];
        rec(j+1,left,ex)
        G=tuple(ss.get(v,()) for g,v in root[j]);B0=allow(w,G);ss[w]=B0;A0=[]
        for b in B0:
            o=[0]*q
            for u,k in zip(b,ws[w]):o[k]=u
            A0.append(lift(o))
        K=len(Z);Z.extend(A0)
        for v in range(1,min(left,len(B0))+1):
            D[w]=v;rec(j+1,left-v,ex and v==len(B0));D.pop(w,None)
        del Z[K:];ss.pop(w,None)
    rec(0,B,True)
    return out,allow.cache_info().currsize

def test(p,t,r,scan):
 F=C.Field(p);M=Model(F,t,r);q=p or 1009
 S=[]
 for x in C.PAIRS:
    Z,c=M.envelopes(*x);S.append((Z,c));print(t,r,x,'envelopes',len(Z),'exact',sum(w['exact'] for w in Z),'cache',c,flush=True)
 if not scan:return
 LL=[v[0] for v in S];
 CM=[[np.array([[C.mod(x,q) for x in R] for R in M.cons(w['basis'],*s)],dtype=np.int64) for w in z] for s,z in zip(C.PAIRS[1:],LL[1:])];out=[]
 for i,A in enumerate(LL[0]):
    B=M.startAB(A['basis']);BM=np.array([[C.mod(x,q) for x in R] for R in B],dtype=np.int64).T;I=weights(M,B);n=list(map(len,I));
    a,AX=precalc(CM[0],BM,I,q); b,BX=precalc(CM[1],BM,I,q)
    tab=[]
    for l in range(len(n)):
        tab.append([ [ n[l]-C.rank_mod(np.concatenate([P,Q],axis=0),q) for Q in BX[l]] for P in AX[l]])
    T=np.zeros((len(a),len(b)),dtype=np.int64)
    for l in range(len(n)):
        K=np.array(tab[l],dtype=np.int64);T+=K[a[:,l,None],b[None,:,l]]
    for j,k in np.argwhere(T>=r):out.append(dict(i=i,j=int(j),k=int(k),dim=int(T[j,k])))
    print('AB',i,'max',int(T.max()),'unrefined survivors',len(out),flush=True)
 Path(f'C-FMM-1202-WIDTH{t}-TRACE-MASK-JOINT-R{r}-CHAR{p}.json').write_text(json.dumps(dict(width=t,r=r,characteristic=p,surviving=out),indent=2)+'\n')
 return out

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=0);pa.add_argument('--width',type=int,default=4);pa.add_argument('--r',type=int,default=11);pa.add_argument('--scan',action='store_true');a=pa.parse_args()
 test(a.p,a.width,a.r,a.scan)
