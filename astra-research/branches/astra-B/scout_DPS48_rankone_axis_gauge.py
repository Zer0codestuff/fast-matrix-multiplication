"""Standard-basis rank48 replay through directly shared rank-one axis maps (not fixed gauge)."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import sys,time,json
from slp_tools import parse,prune,transpose,fmt,calc,info,tensor_ok
HERE=Path(__file__).resolve().parent
BASE=[parse(HERE/'sources'/f'201_{p}.slp',16,48)for p in ('L','R')]+[parse(HERE/'201-Pt.slp',16,48)]
def sign(v):
    return 1 if next((x for x in v if x),0)>=0 else -1
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
def side(t,orient,u,v,c):
    T=BASE[t];N=16;grid=2*c.denominator
    Q=list(T['nodes'][:N]);V=[tuple(grid*int(i==j)for j in range(N))for i in range(N)]
    I={v:(i,1)for i,v in enumerate(V)}
    def emit(p,q=None,c=F(1)):
        i,s=p;A=V[i]
        if q is None:
            c=F(c)*s
            if c==1:return i,1
            if c==-1:return i,-1
            x,d=c.numerator,c.denominator;B=tuple(a*x//d for a in A)
            assert all(b*d==a*x for a,b in zip(A,B,strict=True));new=('sca',i,abs(c));node_sign=1 if c>0 else -1
        else:
            j,r=q;x=s;y=r*c;assert abs(x)==abs(y)==1
            B=tuple(x*a+y*b for a,b in zip(A,V[j],strict=True))
            if not any(B):return None,0
            new=('add',(i,F(x)),(j,F(y)));node_sign=1
        w=sign(B);z=B if w==1 else tuple(-b for b in B)
        if z in I:
            e,f=I[z];return e,f*w
        j=len(Q);Q.append(new);V.append(B if node_sign==1 else tuple(-b for b in B));I[z]=j,w*node_sign
        return j,node_sign
    def add(a,b):
        if a[0]is None:return b
        if b[0]is None:return a
        return emit(a,b)
    idx=[(i,1)for i in range(N)]
    for h in range(4):
        J=[4*i+h if orient==0 else 4*h+i for i in range(4)]
        x=(None,0)
        for i,z in enumerate(v):
            if z:x=add(x,(J[i],z))
        e=emit(x,c=c);assert e[0]is not None
        for i,z in enumerate(u):
            if z:idx[J[i]]=add(idx[J[i]],(e[0],z*e[1]))
    for op,a,b in T['nodes'][N:]:
        if op=='sca':
            i,s=idx[a];idx.append((None,0)if i is None else emit((i,s),c=b))
        else:
            i,s=idx[a[0]];j,r=idx[b[0]];idx.append(add((i,s*a[1]),(j,r*b[1])))
    out=[(idx[i][0],F(idx[i][1])*s)for i,s in T['outputs']]
    assert all(i is not None for i,s in out)
    Q=prune(dict(nin=N,nodes=Q,outputs=out));return sum(info(Q).values()),Q
def examine(a,u,v):
    c=F(-1,1+dot(u,v));ops=[None]*3
    if a==0:ops[0]=(0,u,v,F(1));ops[2]=(0,v,u,c)
    elif a==1:ops[1]=(0,u,v,F(1));ops[0]=(1,v,u,c)
    else:ops[2]=(1,u,v,F(1));ops[1]=(1,v,u,c)
    H=[side(t,*q)if q else(sum(info(BASE[t]).values()),BASE[t])for t,q in enumerate(ops)]
    return sum(s for s,Q in H)+32,[s for s,Q in H],[Q for s,Q in H]
def run():
    t0=time.monotonic();Z=[B for B in product((-1,0,1),repeat=4)if any(B)];U=[z for z in Z if sign(z)>0];N=[];hist={}
    for i,(u,v)in enumerate(product(U,Z)):
        r=1+dot(u,v)
        if not r or abs(r)>3:continue
        if sum(x!=0 for x in u)+sum(x!=0 for x in v)<=2:continue
        for a in range(3):
            s,c,_=examine(a,u,v);N.append((s,c,a,u,v,r));hist[s]=hist.get(s,0)+1
        if i%500==0:print(i,len(N),min(hist),round(time.monotonic()-t0,1),flush=True)
    N.sort();best=[]
    for i,(_,_,a,u,v,d)in enumerate(N[:20]):
        z,c,H=examine(a,u,v);A,B,P=H;C=transpose(P)
        assert tensor_ok(calc(A)[1],calc(B)[1],calc(C)[1])==[0,0,0]
        stem=f'DPS48-RANKONE-AXIS-{i}';rec=dict(axis=a,u=u,v=v,det=d,linear=z,slots=c,slps=[])
        if i<8 or z<=200:
            for k,T in zip(('L','R','Pt','P'),(A,B,P,C),strict=True):
                fn=f'{stem}-{k}.slp';(HERE/fn).write_text(fmt(T));rec['slps'].append(fn)
        best.append(rec)
    Q=dict(scoped_gauges=len(N),best_linear=N[0][0],best=best,histogram=hist,source='public DPS rank48 standard tensor and exact SLPs',secs=time.monotonic()-t0,scope='one rank-one ternary axis map, all external basis work charged, determinant magnitude <=3; top20 tensor-verified')
    (HERE/'DPS48-RANKONE-AXIS-PILOT.json').write_text(json.dumps(Q,indent=2)+'\n');print({k:v if k not in ('best','histogram')else v[:4]if isinstance(v,list)else len(v)for k,v in Q.items()},flush=True)
if __name__=='__main__':run()
