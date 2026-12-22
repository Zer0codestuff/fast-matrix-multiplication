#!/usr/bin/env python3
"""Exact Borel-weight block allocation/mandatory footprint propagation after relaxed pair sweeps."""
from collections import defaultdict, Counter
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import argparse,json
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from scout_C1202_trace_mask_generic_width_borel import Model
from scout_C1208_two_ranktwo_masks_borel_model import ModelTwo
from scout_C1203_trace_mask_sparse_weight_engine import pairgroups

def mul(M,E):
 return [[sum(x*v for x,v in zip(row,col)) for col in zip(*E)] for row in M]

def exactE(M,LL,z):
 U=[LL[i][z[k]] for i,k in enumerate('ijk')];B=M.startAB(U[0]['basis']);Z=M.cons(U[1]['basis'],0,2)+M.cons(U[2]['basis'],1,2);
 DC=[[sum(a*b for a,b in zip(x,v)) for v in B] for x in Z];E=M.F.null(DC,len(B));N=[list(sum(c*v[x] for c,v in zip(y,B)) for x in range(len(M.triples))) for y in E]
 Y={}
 for x in N:
    w={M.weight(q) for q,v in zip(M.triples,x) if v};assert len(w)==1;Y.setdefault(w.pop(),[]).append(x)
 return U,Y

def cap_from_footprints(M,U,Y):
 F=M.F;P={x:j for j,x in enumerate(M.triples)}; ff=[pairgroups(M,s) for s in C.PAIRS]; proj=[{} for s in C.PAIRS];
 for w,R in Y.items():
    for i,(m,n) in enumerate(C.PAIRS):
        s=3-m-n;P2,_,G=ff[i];
        for k,z in enumerate(M.W[s]):
            v=tuple(a-b for a,b in zip(w,z));
            if v not in G:continue
            row=[]
            for h in G[v]:
                j=[0]*3;j[m],j[n]=P2[h];j[s]=k;row.append(P[tuple(j)])
            a=proj[i].setdefault(v,{});a.setdefault(w,[]).append(row)
 return ff,proj

def contact(M,U,Y,al,pre):
 F=M.F;G={w:[v.copy() for v in Y[w]] if d else [] for w,d in al.items()};P={z:i for i,z in enumerate(M.triples)};groups={};
 for r,z in enumerate(M.triples):groups.setdefault(M.weight(z),[]).append(r)
 T0=tuple(M.native[0].reshape(-1)); zero=tuple(0 for _ in range(M.N));
 def equations(B,rows):return F.null(B,rows)
 def image_map(B,lin):return [[x[j] for j in lin] for x in B]
 ff,proj=pre; Bdims=[dict(zip((k for k in ff[i][2]),(0,)*len(ff[i][2]))) for i in range(3)]
 for i,(m,n) in enumerate(C.PAIRS):
    x=M.footprint(M.native,m,n);Bdims[i]={k:x[k]+U[i]['alloc'].get(k,0) for k in x}
 for _ in range(100):
    changed=False;Cq=defaultdict(list);must={w:G[w] if len(G[w])==d else [] for w,d in al.items()}
    must.setdefault(zero,[]);must[zero]=must[zero]+[T0]
    for w,B in must.items():
        if len(F.red(B)[1])>al.get(w,0):return 'native_or_fixed_overbudget',w,None
    for i,(m,n) in enumerate(C.PAIRS):
        for w,FS in proj[i].items():
            if not FS:continue
            J=[]
            for u,XX in FS.items():
                for rr in XX:J+=image_map(must.get(u,[]),rr)
            b=Bdims[i][w];S,ps=F.red(J)
            if len(S)>b:return 'mandatory_footprint',i,w
            if len(S)==b:
                for u,XX in FS.items():
                    for rr in XX:
                        H=image_map(G[u],rr)
                        for h in F.null(S,len(rr)):
                            row=[sum(t*q for t,q in zip(h,v)) for v in H];
                            if any(row):Cq[u].append(row)
    for w,B in G.items():
        if not B:continue
        for h,(i,j) in enumerate(M.rr):
            v=list(w);v[i]+=1;v[j]-=1;v=tuple(v);R=groups.get(v,[])
            if not R:continue
            V=[]
            for X in B:
                Z=[Q(0)]*len(M.triples)
                for a,p in zip(X,M.triples):
                    if not a:continue
                    for g in range(3):
                        for k,c in M.act(g,h,p[g]).items():s=list(p);s[g]=k;Z[P[tuple(s)]]+=a*c
                V.append([Z[z] for z in R])
            E=[ [X[r] for r in R] for X in G.get(v,[])];
            for f in F.null(E,len(R)):
                y=[sum(x*z for x,z in zip(f,row)) for row in V];
                if any(y):Cq[w].append(y)
    for w,C0 in Cq.items():
        B=G[w];u=F.null(C0,len(B));
        if len(u)<al[w]:return 'linear_shrink',w,None
        if len(u)<len(B):G[w]=mul(u,B);changed=True
    if not changed:break
 return None,{w:len(B) for w,B in G.items()},[w for w in G if len(G[w])>al[w]]

def baseline_caps(M,U,Y,pre):
 ff,Pr=pre;F=M.F;z={w:len(B) for w,B in Y.items()};
 for i,(m,n) in enumerate(C.PAIRS):
    for w,G in Pr[i].items():
        if not G:continue
        core={}
        T0=list(M.native[0].reshape(-1));
        for rho,XX in G.items():
            core[rho]=[[T0[k] for k in row] for row in XX]
        native=[r for rows in core.values() for r in rows]; N=F.null(native,len(next(iter(G.values()))[0]));
        for rho,XX in G.items():
            B=Y[rho]
            for row in XX:
                C0=[[sum(x*V0[k] for x,k in zip(t,row)) for V0 in B] for t in N];
                b=len(F.red(C0)[1]);z[rho]=min(z[rho],len(B)-b+U[i]['alloc'].get(w,0))
 return z

def allocs(Y,caps,r):
 WW=list(Y);
 def rec(j,L,A):
    if j==len(WW):
        if not L:yield A.copy()
        return
    w=WW[j];d=min(caps[w],L)
    for h in range(d+1):
        if h+sum(caps[x] for x in WW[j+1:])<L:continue
        A[w]=h;yield from rec(j+1,L-h,A)
 yield from rec(0,r,{})

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--one',action='store_true');pa.add_argument('--limit',type=int,default=2000);a=pa.parse_args()
 r=11 if a.one else 10;M=Model(C.Field(0),4,r) if a.one else ModelTwo(C.Field(0),4,r);Ls=[M.envelopes(*q)[0] for q in C.PAIRS];tag='TRACE' if a.one else 'BOTH';
 pp=Path('C-FMM-1204-WIDTH4-PAIR-CAPS-R11-CHAR0.json' if a.one else 'C-FMM-1209-WIDTH4-TWO-RANKTWO-MASK-PAIR-CAPS.json');data=json.loads(pp.read_text())['surviving'];
 out=[];stat=Counter()
 for n,z in enumerate(data[:a.limit]):
    U,Y=exactE(M,Ls,z);pre=cap_from_footprints(M,U,Y);fail=Counter();N=0
    for h in allocs(Y,baseline_caps(M,U,Y,pre),r):
        N+=1;res,B,c=contact(M,U,Y,h,pre)
        if res is None:out.append(dict(case=z,dim=sum(len(v) for v in Y.values()),actual=[(w,n) for w,n in h.items() if n],relaxed=[(w,n) for w,n in B.items() if n],freeweights=c))
        else:fail[res]+=1
    stat.update(fail);stat['alloc']+=N
    if n%10==0 or len(data)<30:print(tag,n,z['i'],z['j'],z['k'],'alloc',N,'fail',dict(fail),'survivors',len(out),flush=True)
 Path(f'C-FMM-1210-WIDTH4-{tag}-R{r}-EXACT-FLAG-REFINEMENT.json').write_text(json.dumps(dict(data=len(data),tested=min(len(data),a.limit),stat=dict(stat),survivors=out),indent=2)+'\n')
