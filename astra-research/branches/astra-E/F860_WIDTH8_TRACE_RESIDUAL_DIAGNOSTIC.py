#!/usr/bin/env python3
from fmm_F857_width8_multi_term_cross_shift_scout import *
p=101;L=-3
X11t=[(transpose_factor(A),C,B) for A,B,C in X11]
X19=[tuple(mod(f,p) for f in t) for t in X11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in X8]]
st=tuple(10*i+j for i,j in product((1,2),repeat=2))
SD=[tuple(mod(f,p) for f in t) for t in SS]
wanted={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9)for k,j in product((1,2),repeat=2)}
Rng=Random(860)
best=float("inf")
count=0;good=0
for i,j in product(range(19),range(7)):
    A0,B0,C0=X19[i]
    e=val(B0);a=tuple(B0.get((k,e),0)for k in st)
    b=tuple(SD[j][1].get((k,0),0)for k in st)
    chart=match(a,b,p,Rng,0)
    if chart is None:continue
    Y=X19+[tuple(f for f in t)for t in isog(*chart,p)]
    A1,B1,C1=Y[19+j]
    ce=val(C0);B=shift(B0,-e);A=shift(A0,e+ce);C=shift(C0,-ce)
    g=val(A)+val(C)
    c0=gen(Y,i,19+j,0,L,p);c1=gen(Y,i,19+j,1,L,p)
    f0=solver(c0,p);f1=solver(c1,p)
    for h in range(L,g-L+1):
        R=target(B,A,shift(C1,-h),p);S=target(B,shift(A1,h),C,p)
        X=f0(R);Z=f1(S)
        if X is None or Z is None:continue
        count+=1
        for md in (0,1):
          for rep in range(6):
            w=(X,Z)[md] if rep==0 else solver((c0,c1)[md],p,randomize=Rng)((R,S)[md])
            Y1=update(Y,w,p)
            cand=gen_second(Y1,i,19+j,1-md,L,p,extend=True)
            cand2=[(key,trace_col(col,p)) for key,col in cand]
            v=solver(cand2,p)(trace_col((S,R)[md],p))
            if v is None:continue
            good+=1
            W=getmerge(update(Y1,v,p),i,j,A,B,C,A1,C1,h,p)
            E=brent(W,p)
            for k,z in wanted.items():put(E,k,-z,p)
            err=len(E)
            if err<best:
                best=err
                print('best error',err,'seed',i,j,h,md,rep,'coeffs',list(E.items())[:25],flush=True)
            if nil_flag(W,wanted,p) is not None:
                print('WIN',i,j,h,md,rep,flush=True)
                V=nil_flag(W,wanted,p)
                with open('F860-width8_r25_p101.json','w') as f:json.dump([[[[i,e,x]for (i,e),x in f.items()]for f in t]for t in V],f)
                raise SystemExit
print('count',count,'good',good,'best',best)
