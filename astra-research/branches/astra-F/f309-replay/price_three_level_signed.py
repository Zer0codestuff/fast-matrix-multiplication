from pathlib import Path
import numpy as np
from math import exp,sqrt,ceil
import json,sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f307-replay'))
from check_three_level_operator import build
def bfgs(f,x,iterations=140):
    I=np.eye(len(x));H=I.copy(); fx,g=f(x)
    for it in range(iterations):
        p=-H@g;sl=float(g@p)
        if sl>-1e-13:break
        a=1.
        for _ in range(35):
            xx=x+a*p
            if np.max(np.abs(xx))>18: a*=.5;continue
            val,gg=f(xx)
            if val<=fx+1e-4*a*sl:break
            a*=.5
        else:break
        if a<1e-9:break
        s=xx-x;y=gg-g; sy=float(s@y)
        if sy>1e-12:
            c=H@y; H=H + (sy+y@c)/(sy*sy)*np.outer(s,s) -(np.outer(c,s)+np.outer(s,c))/sy
        else:
            H=I.copy()
        x=xx;fx=val;g=gg
    return x
def max_entry(bank):
    U,V,W=np.array(bank,dtype=float).transpose(1,0,2);out=[]
    for j in range(W.shape[1]):
        ids=np.flatnonzero(W[:,j]); aa=U[ids];bb=V[ids];A=aa@aa.T;B=bb@bb.T
        def f(x):
            z=np.exp(x/2);p,P=np.linalg.eigh(z[:,None]*A*z[None,:]);q,Q=np.linalg.eigh(B/z[:,None]/z[None,:])
            return (p[-1]+q[-1])/2,(p[-1]*P[:,-1]**2-q[-1]*Q[:,-1]**2)/2
        x=bfgs(f,np.log(np.sqrt(np.diag(B)/np.diag(A))))
        D=100000
        r=[max(1,int(round(v*D))) for v in np.exp(x)];z=np.sqrt(np.array(r)/D)
        g1=np.linalg.eigvalsh(z[:,None]*A*z[None,:])[-1]; g2=np.linalg.eigvalsh(B/z[:,None]/z[None,:])[-1]
        q1=ceil(1000*g1)+1;q2=ceil(1000*g2)+1
        out.append(dict(ids=ids.tolist(),denominator=D,weights=r,top1000=q1,bottom1000=q2))
    ans=max((z['top1000']+z['bottom1000'])/2000 for z in out)
    print('signed max macro',ans,'levelbase',ans**(1/3),'active',max(len(z['ids']) for z in out),flush=True)
    return out
def frob(bank):
    U,V,W=np.array(bank,dtype=float).transpose(1,0,2)
    A=U@U.T;B=(V@V.T)*(W@W.T)
    def f(x):
        z=np.exp(x/2)
        p,P=np.linalg.eigh(A/z[:,None]/z[None,:]);q,Q=np.linalg.eigh(z[:,None]*B*z[None,:])
        return np.log(p[-1])+np.log(q[-1]),-P[:,-1]**2+Q[:,-1]**2
    x=bfgs(f,np.log(np.sqrt(np.diag(A)/np.diag(B))),180)
    D=100000;r=[max(1,int(round(D*u))) for u in np.exp(x)];z=np.sqrt(np.array(r)/D)
    g1=np.linalg.eigvalsh(A/z[:,None]/z[None,:])[-1];g2=np.linalg.eigvalsh(z[:,None]*B*z[None,:])[-1]
    q1=ceil(1000*g1)+1;q2=ceil(1000*g2)+1
    print('signed frob macro',sqrt(q1*q2)/1000,'per level',(q1*q2/1e6)**(1/6),flush=True)
    return dict(denominator=D,weights=r,unpaired1000=q1,pair1000=q2)
if __name__=='__main__':
    bank=build();r={'max':max_entry(bank)}
    p=Path(__file__).resolve().parent/'rational_weights.json';p.write_text(json.dumps(r)+'\n')
    r['frob']=frob(bank)
    p.write_text(json.dumps(r)+'\n')
