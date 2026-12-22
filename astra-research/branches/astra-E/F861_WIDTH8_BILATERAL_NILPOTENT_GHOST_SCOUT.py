#!/usr/bin/env python3
"""Permit opposite cross ghosts simultaneously to complete a nilpotent residual block."""
from fmm_F857_width8_multi_term_cross_shift_scout import *
p=101;L=-3
X11t=[(transpose_factor(A),C,B) for A,B,C in X11]
X19=[tuple(mod(f,p) for f in t) for t in X11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in X8]]
st=tuple(10*i+j for i,j in product((1,2),repeat=2))
SD=[tuple(mod(f,p) for f in t) for t in SS]
wanted={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9)for k,j in product((1,2),repeat=2)}
Rng=Random(861)
tries=0
def run(i,j,h,params):
    global tries
    A0,B0,C0=X19[i]
    e=val(B0);a=tuple(B0.get((k,e),0)for k in st)
    b=tuple(SD[j][1].get((k,0),0)for k in st)
    chart=match(a,b,p,Rng,0)
    if chart is None:return
    Y=X19+[tuple(f for f in t)for t in isog(*chart,p)]
    A1,B1,C1=Y[19+j]
    ce=val(C0);B=shift(B0,-e);A=shift(A0,e+ce);C=shift(C0,-ce)
    g=val(A)+val(C)
    c0=gen(Y,i,19+j,0,L,p);c1=gen(Y,i,19+j,1,L,p)
    f0=solver(c0,p);f1=solver(c1,p)
    R=target(B,A,shift(C1,-h),p);S=target(B,shift(A1,h),C,p)
    for ox,nx,v,sh,bc,cc,alpha,mode in params:
        if mode==0:ghost=(sh,10*ox+bc,10*nx+cc,0)
        else:ghost=(sh,10*nx+bc,10*ox+cc,0)
        r=(R,S)[mode].copy(); put(r,ghost,alpha,p)
        X=(f0,f1)[mode](r)
        if X is None:continue
        Y0=update(Y,X,p)
        D=gen_second(Y0,i,19+j,1-mode,L,p,extend=True)
        for sw in (0,1):
            # Two complementary triangularizations of opposite cross rank-one ghosts.
            dst,src=(nx,ox) if sw==0 else (ox,nx)
            OO=[z for z in range(1,9) if z not in (ox,nx)]+[dst,src]
            order={z:u for u,z in enumerate(OO)}
            DD=[(key,mixed_col(col,dst,src,v,order,p))for key,col in D]
            t=(S,R)[mode].copy();put(t,ghost,-alpha,p)
            tries+=1
            q=solver(DD,p)(mixed_col(t,dst,src,v,order,p))
            if q is None:continue
            W=wgauge(getmerge(update(Y0,q,p),i,j,A,B,C,A1,C1,h,p),[(dst,src,v)],p)
            W=collateral_flag(W,p,OO)
            assert brent(W,p)==wanted
            print('WIN',i,j,h,ox,nx,v,sh,bc,cc,alpha,mode,sw,'tries',tries,flush=True)
            with open('F861-width8_r25_p101.json','w') as f:json.dump({'recipe':[i,j,h,ox,nx,v,sh,bc,cc,alpha,mode,sw],'X':X,'Y':q,'tape':[[[[i,e,x]for (i,e),x in f.items()]for f in t]for t in W]},f)
            return True

if __name__=='__main__':
    cases=[
      (4,2,-3,(2,7,1,22,2,2,1,0)),
      (4,2,-3,(2,7,-1,22,2,2,-1,1)),
      (2,2,-3,(2,7,1,22,2,2,1,0)),
      (0,1,-2,(2,8,1,12,2,2,-1,0)),
      (0,1,-2,(2,8,1,22,2,2,1,0)),
    ]
    for i,j,h,pp in cases:
        params=[pp]
        o,n,v,a,b,c,k,mode=pp
        params.extend((x,y,u,a,b,c,s,m)for x,y,u,s,m in product(range(1,7),(7,8),(1,-1),(1,-1,2,-2),(0,1)))
        if run(i,j,h,params):raise SystemExit
        print('checked seed',i,j,h,'tries',tries,flush=True)
