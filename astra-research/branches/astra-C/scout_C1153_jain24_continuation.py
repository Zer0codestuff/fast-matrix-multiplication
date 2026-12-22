#!/usr/bin/env python3
"""Rigidly bounded public-seed continuation; a numerical result only."""
from pathlib import Path
import numpy as np
import argparse, json, time
from scout_C1152_jain25_remove_one import data,balance,Brent,jac


def pack(xs): return np.concatenate([x.ravel() for x in xs])
def unpack(x):return balance([z.reshape(8,24) for z in np.split(x,3)])


def track(seed,T,slot,drift,max_tries):
    X=balance([np.delete(a,slot,axis=1) for a in seed])
    R=np.einsum("i,j,k->ijk",*(a[:,slot] for a in seed)).ravel()
    t=T.ravel()
    s=0.;h=.075;acc=0;log=[];I=np.eye(512)
    for it in range(max_tries):
        h=min(1-s,h)
        if h<2e-6: break
        j=jac(X); k=j@j.T
        lam=max(1e-12,1e-11*np.median(np.diag(k)))
        z=pack(X)
        pred=j.T@np.linalg.solve(k+lam*I,R)
        if drift:
            g=z-j.T@np.linalg.solve(k+lam*I,j@z)
            pred-=drift*g
        U=unpack(z+h*pred)
        target=t-(1-s-h)*R
        err=Brent(U)-target
        e0=np.linalg.norm(err)
        cnt=0
        for cnt in range(14):
            if np.linalg.norm(err)<2e-10: break
            j2=jac(U); k2=j2@j2.T
            w=np.linalg.solve(k2+lam*I,err)
            step=j2.T@w
            old=np.linalg.norm(err)
            for s2 in (1.,.5,.25,.125):
                V=unpack(pack(U)-s2*step)
                E=Brent(V)-target
                new=np.linalg.norm(E)
                if new<old:
                    U=V;err=E;break
            else:
                lam*=5
        e=np.linalg.norm(err)
        high=float(np.prod(np.vstack([np.linalg.norm(x,axis=0) for x in U]),axis=0).max())
        if e<2e-9 and high<1e5:
            X=U;s+=h;acc+=1
            if len(log)<120:
                log.append(dict(s=s,residual=float(e),top_norm=high,step=h,start_residual=float(e0),corrections=cnt+1))
            if s>=1-1e-12:break
            h*=1.33 if cnt<4 else 1.07
        else:h*=.5
    return X,dict(slot=slot,drift=drift,progress=s,attempts=it+1,accepted=acc,
                  last_relative_residual=float(np.linalg.norm(Brent(X)-(t-(1-s)*R))),samples=log)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--slots",default="8,23,9,15,0,5")
    parser.add_argument("--drifts",default="0,.65")
    parser.add_argument("--attempts",type=int,default=80)
    args=parser.parse_args()
    X,T=data()
    start=time.monotonic()
    out=[]
    for slot in map(int,args.slots.split(',')):
        for drift in map(float,args.drifts.split(',')):
            Y,result=track(X,T,slot,drift,args.attempts)
            result['elapsed_total']=round(time.monotonic()-start,3)
            out.append(result)
            print({k:v for k,v in result.items() if k!='samples'},flush=True)
            if result["progress"]>=1.-1e-12:
                np.savez(f"C-FMM-1153-NUMERIC-R24-slot-{slot}-d-{drift}.npz",a=Y[0],b=Y[1],c=Y[2],target=T)
    Path("C-FMM-1153-JAIN24-NUMERIC-CONTINUATION.json").write_text(json.dumps(dict(numerical_only=True,results=out),indent=2)+"\n")
if __name__=="__main__":
    main()
