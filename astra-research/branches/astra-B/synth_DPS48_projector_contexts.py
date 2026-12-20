"""Cross-context SLP compile of the B partial-projector family, exact Q costs."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from pathlib import Path
import json,time,sys
from slp_tools import CANO,UNIT,SCALE,ADD,calc,info,prune,transpose,tensor_ok,fmt
from scout_DPS48_F37_curve_arithmetic import base,ref,emit
from synth_DPS48_nonbaseline_two_driver import load

def matrix(t,I,P):return [[I[i][j]+(t-1)*P[i][j]for j in range(16)]for i in range(16)]
def mm(M,V):return tuple(sum((w*x for w,x in zip(R,V,strict=True)if w and x),F(0))for R in M)
def mulvec(D,W):return tuple(d*w for d,w in zip(D,W,strict=True))
def portfolio(t, pal, phase, mask, mode, d=None):
    old=pal[phase];O,X=calc(old);n=old['nin'];V0,N0=old['nodes'],old['outputs'];I=[UNIT(n,i)for i in range(n)]
    H=matrix(1/t if phase==0 else t,I,P[phase]);D=[F(1)]*n if d is None else d
    C=[[F(int(i==j))*D[i]for j in range(n)]for i in range(n)]
    T=[[h*d for h in R]for R,d in zip(H,D,strict=True)]
    Goals=[mm(T if r in L else C,W)for r,W in enumerate(X)]
    V=[('in',i,0)for i in range(n)];U=list(I);Pad={q:i for i,q in enumerate(I)}
    def lookup(w):
        if not any(w):return None,F(0)
        q=CANO(w);i=Pad.get(q,-1)
        if i<0:return None
        return i,F(1 if U[i]==w else -1)
    def get(g):return tuple(F(0)for _ in range(n))if g[0] is None else SCALE(U[g[0]],g[1])
    def insert(q,node):
        old=lookup(q)
        if old is not None:return old
        s=len(U);U.append(q);V.append(node);Pad[CANO(q)]=s;return s,F(1)
    def scale(u,g):
        if u[0] is None:return None,F(0)
        h=g*u[1]
        if abs(h)==1:return(u[0],h)
        return insert(SCALE(U[u[0]],h),('sca',u[0],h))
    def add(a,b):
        if a[0] is None:return b
        if b[0] is None:return a
        return insert(ADD(get(a),get(b)),('add',a,b))
    def copy(old, ins):
        R=list(ins)
        for op,a,b in old['nodes'][n:]:
            if op=='sca':w=scale(R[a],b)
            else:w=add(scale(R[a[0]],a[1]),scale(R[b[0]],b[1]))
            R.append(w)
        return [scale(R[j],s)for j,s in old['outputs']]
    def columns(H):
        R=[]
        for W in zip(*H,strict=True):
            z=None,F(0)
            for i,w in enumerate(W):
                if w:z=add(z,scale((i,F(1)),w))
            R.append(z)
        return R
    Q=copy(old,columns(C));R=copy(old,columns(T))
    if mode=='delta':
        E=[[a-b for a,b in zip(u,v,strict=True)]for u,v in zip(T,C,strict=True)]
        S=copy(old,columns(E));R=[add(Q[r],z)for r,z in enumerate(S)]
    out=[(R if r in L else Q)[r]for r in range(48)]
    W=prune(dict(nin=n,nodes=V,outputs=out));assert calc(W)[1]==Goals,(str(t),phase,mode,[(i,a,b)for i,(a,b)in enumerate(zip(calc(W)[1],Goals,strict=True))if a!=b][:3])
    return W,sum(info(W).values())

def go(M):
    ts=[F(1),F(-1),F(1,2),F(2),F(-1,2),F(-2),F(3,2),F(2,3),F(3),F(1,3)]
    p=[base];K='201-balanced'
    try:p.append(load(K))
    except FileNotFoundError:pass
    modes=('clone','delta')
    W=[];tm=time.monotonic()
    for t in ts:
        F1=[]
        for po in p:
            Q=[]
            for j in range(2):
                U=[]
                _,r=calc(po[j])
                D=T=matrix(1/t if j==0 else t,[UNIT(16,i)for i in range(16)],P[j])
                Y=[mm(T,x)if k in L else x for k,x in enumerate(r)]
                Z=emit(po[j],Y)
                for mode in modes:U.append(portfolio(t,po,j,L,mode))
                U.append(Z);Q.append(min(U,key=lambda x:x[1]))
            # Identity/trace baseline must follow the corresponding scaled seed.
            Q.append((po[2],sum(info(po[2]).values())))
            V=[q[0]for q in Q];lev=sum(q[1]for q in Q)+32
            assert tensor_ok(calc(V[0])[1],calc(V[1])[1],calc(transpose(V[2]))[1])==[0,0,0]
            F1.append((lev,V,[q[1]for q in Q]))
        a,S,C=min(F1,key=lambda x:x[0]);item=dict(t=str(t),arithmetic=a,phase_cost=C,matched=[s[0]for s in F1]);W.append(item)
        if t==1:assert a==201
        if a<201 or t==F(-1):
            for k,U in zip(('L','R','Pt','P'),(*S,transpose(S[2])),strict=True):Path(f'DPS48-PROJECTOR-CONTEXTS-{t.numerator}-{t.denominator}-{k}.slp').write_text(fmt(U))
        print(item,time.monotonic()-tm,flush=True)
    Path('DPS48-PROJECTOR-SLP-CONTEXTS.json').write_text(json.dumps(W,indent=2)+'\n')

H=json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes());L=set(H['partial_slots']);P=[[[F(v)for v in R]for R in M]for M in H['projectors']]
if __name__=='__main__':go('small')
