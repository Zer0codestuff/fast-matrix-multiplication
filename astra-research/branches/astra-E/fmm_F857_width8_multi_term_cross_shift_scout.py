#!/usr/bin/env python3
"""Try genuinely mixed old/local retained supports via exact Laurent cross-space solves."""
import argparse, json, time, sys
from random import Random
from itertools import product
from collections import defaultdict
from F769_width8_cross_companion_LAURENT_flip_scout import SS,isog,inv2
from F757_verify_width6_geometric_upper19 import X11,X8,transpose_factor,rowmap
from F763_integral_corner_LAURENT_JET_SCOUT import brent
OLD_N=19
LIDS=[10*i+j for i in range(7,9) for j in (1,2)]
OIDS=[10*i+j for i in range(1,7) for j in (1,2)]
def get_sources(split,p):
    from fmm_F815_short_width_crossed_families_exact import source
    from F770_width6_allchar_BCLR_cross_jet_scout import X10
    from F761_integral_corner_scout import X13
    base=source(split,p)[0]
    if split==7:
        local=[({(10+i,0):1},{(10*i+j,0):1},{(10+j,0):1})for i,j in product((1,2),repeat=2)]
    elif split==6:local=SS
    elif split==5:local=X10
    elif split==4:local=X13
    else:raise ValueError(split)
    return base,local
def isog_local(X,P,T,p,split):
    Q=inv2(P,p);V=inv2(T,p)
    for A,B,C in X:
        a={};b={};c={}
        for (i,e),v in A.items():
            w,k=divmod(i,10)
            for u in (1,2):put(a,(10*(w+split)+u,e),v*Q[pos(u,k)],p)
        for (i,e),v in B.items():
            x,y=divmod(i,10)
            for u,w in product((1,2),repeat=2):put(b,(10*u+w,e),v*P[pos(x,u)]*T[pos(w,y)],p)
        for (i,e),v in C.items():
            w,k=divmod(i,10)
            for u in (1,2):put(c,(10*(w+split)+u,e),v*V[pos(k,u)],p)
        yield a,b,c
from F769_width8_cross_companion_LAURENT_flip_scout import pos
def mod(M,p):
    return {k:x.numerator*pow(x.denominator,-1,p)%p for k,x in M.items() if x.numerator%p}
def put(D,k,x,p):
    v=(D.get(k,0)+x)%p
    if v:D[k]=v
    else:D.pop(k,None)
def val(M):
    return min(d for i,d in M)
def shift(M,q):
    return {(i,e+q):x for (i,e),x in M.items()}
def mm(a,b,p):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%p for i,j in product(range(2),repeat=2))
def tr(a):return a[0],a[2],a[1],a[3]
def det(a,p):return (a[0]*a[3]-a[1]*a[2])%p
def frame(a):
    x,y=a
    u,v=(0,1) if x else (1,0)
    return x,u,y,v
def split(a,p):
    for i,j in product(range(2),repeat=2):
        v=a[2*i+j]
        if v:
            return tuple(a[2*k+j] for k in range(2)),tuple(a[2*i+k]*pow(v,-1,p)%p for k in range(2))
def match(a,b,p,rng,move):
    if bool(det(a,p))!=bool(det(b,p)):return
    if det(a,p):
        u=(1,0,0,1) if not move else (1,rng.randrange(p),rng.randrange(p),1)
        if not det(u,p):return
        v=mm(inv2(b,p),mm(inv2(u,p),a,p),p)
        return tr(u),tr(v)
    x,y=split(a,p);z,w=split(b,p)
    x,y,z,w=map(frame,(x,y,z,w))
    U=(1,0,0,1) if not move else (1,rng.randrange(-2,3)%p,0,rng.randrange(1,p))
    V=(1,0,0,1) if not move else (1,rng.randrange(-2,3)%p,0,rng.randrange(1,p))
    K=mm(x,mm(U,inv2(z,p),p),p);J=mm(y,mm(V,inv2(w,p),p),p)
    assert a==mm(mm(K,b,p),tr(J),p)
    return tr(K),J

def mul(A,B,p):
    D={}
    for (i,e),x in A.items():
        for (j,f),y in B.items():put(D,(i,j,e+f),x*y,p)
    return D

def colfor(U,T,leg,ex,fl,p):
    # old B/new C or local C/new old B, using A already paired with one long mode.
    return {(a,l,ex,e+fl) if leg==2 else (a,ex,l,e+fl):x
            for (a,l,e),x in U.items() if e+fl<=0}
def target(A,B,C,p):
    out={}
    for (a,e),x in A.items():
        for (b,f),y in B.items():
            for (c,g),z in C.items():
                if e+f+g<=0:put(out,(a,b,c,e+f+g),-x*y*z,p)
    return out

def gen(Y,oi,li,mode,L,p):
    cand=[]
    for qi,(A,B,C) in enumerate(Y):
        if qi in (oi,li):continue
        old=qi<OLD_N
        if mode==0:leg=2 if old else 0; ext=LIDS if old else OIDS
        else:leg=0 if old else 2; ext=LIDS if old else OIDS
        other=B; one=C if leg==0 else A
        # Short index is the B factor in input lap; col coordinates built accordingly.
        E=mul(other,one,p)
        e=min(d for a,b,d in E)
        for t in range(L-e,1-e):
            for id in ext:
                cand.append(((qi,leg,id,t),colfor(E,qi,leg,id,t,p)))
    return cand

def solver(cand,p,ban=None,randomize=None):
    if randomize is not None:
        cand=cand[:];randomize.shuffle(cand)
    bas={}
    for j,(k,col) in enumerate(cand):
        if ban and k[0] in ban:continue
        col=col.copy();x={j:1}
        while col:
            t=min(col)
            if t not in bas:
                z=pow(col[t],-1,p)
                bas[t]=({k:w*z%p for k,w in col.items()},{k:w*z%p for k,w in x.items()})
                break
            c=col[t];b,y=bas[t]
            for k,w in b.items():put(col,k,-c*w,p)
            for k,w in y.items():put(x,k,-c*w,p)
    def solve(rhs):
        col=rhs.copy();x={}
        while col:
            t=min(col)
            if t not in bas:return
            c=col[t];b,y=bas[t]
            for k,w in b.items():put(col,k,-c*w,p)
            for k,w in y.items():put(x,k,c*w,p)
        return [(cand[j][0],w) for j,w in x.items()]
    return solve

def update(Z,X,p):
    Y=[[f.copy() for f in t] for t in Z]
    for (idx,leg,key,expo),v in X:
        put(Y[idx][leg],(key,expo),v,p)
    return Y

def gen_second(Y,oi,li,mode,L,p,extend=False):
    cand=[]
    for qi,(A,B,C) in enumerate(Y):
        if qi in (oi,li):continue
        old=qi<OLD_N
        if mode==0:leg=2 if old else 0; ext=LIDS if old else OIDS
        else:leg=0 if old else 2; ext=LIDS if old else OIDS
        if extend:ext=OIDS+LIDS
        one=C if leg==0 else A
        E=mul(B,one,p)
        e=min(d for a,b,d in E)
        for t in range(L-e,1-e):
            for id in ext:
                cand.append(((qi,leg,id,t),colfor(E,qi,leg,id,t,p)))
    return cand

def full_pair(Y,indices,leg,L,p):
    # All coefficients on this leg are solved together, holding the others exactly fixed.
    # This permits native corrections rather than forcing each native coefficient from the seed.
    cand=[]
    for i,(A,B,C) in enumerate(Y):
        D=mul(B,A if leg==2 else C,p)
        d=min(e for a,q,e in D)
        for t in range(L-d,1-d):
            cand.append(((i,leg,0,t),{(a,q,e+t):z for (a,q,e),z in D.items() if e+t<=0}))
    g=solver(cand,p)
    Y=[[f.copy() for f in t]for t in Y]
    for i in range(len(Y)):Y[i][leg]={}
    for key in indices:
        if leg==2:
            i,j=divmod(key,10)
            r={(10*k+j,10*i+k,0):1 for k in (1,2)}
        else:
            i,k=divmod(key,10)
            r={(10*k+j,10*i+j,0):1 for j in (1,2)}
        x=g(r)
        if x is None:return
        for (i,l,k,e),z in x:
            put(Y[i][l],(key,e),z,p)
    return Y

def getmerge(Y,i,j,A,B,C,A1,C1,s,p):
    W=[[f.copy() for f in t]for t in Y]
    MM0=A.copy();MM2=C.copy()
    for k,v in shift(A1,s).items():put(MM0,k,v,p)
    for k,v in shift(C1,-s).items():put(MM2,k,v,p)
    W[i]=[MM0,B,MM2]
    W.pop(OLD_N+j)
    return W

def wgauge(Y,arrows,p):
    Y=[[f.copy() for f in t] for t in Y]
    for dst,src,v in arrows:
        for A,B,C in Y:
            for (i,e),x in list(A.items()):
                if i//10==src:put(A,(10*dst+i%10,e),v*x,p)
            for (i,e),x in list(C.items()):
                if i//10==dst:put(C,(10*src+i%10,e),-v*x,p)
    return Y

def collateral_flag(W,p,order,up=0,vp=0):
    # Positive error first reramified by a factor larger than any weight gap.
    M=17+abs(up)+abs(vp)
    w={u:k for k,u in enumerate(order)}
    u=lambda i:up if i==2 else 0
    v=lambda i:vp if i==2 else 0
    out=[]
    for A,B,C in W:
        out.append([{(i,e*M+w[i//10]+u(i%10)):z for (i,e),z in A.items()},
                    {(i,e*M-u(i//10)-v(i%10)):z for (i,e),z in B.items()},
                    {(i,e*M-w[i//10]+v(i%10)):z for (i,e),z in C.items()}])
    return out

def allowed(k,order,up=0,vp=0):
    a,b,c,e=k
    shifted=order[b//10]-order[c//10]+up*(int(b%10==2)-int(a//10==2))+vp*(int(c%10==2)-int(a%10==2))
    return e==0 and shifted>0

def mixed_col(col,dst,src,v,order,p):
    r={}
    for (a,b,c,e),x in col.items():
        wb= b//10;wc=c//10
        bs=[(b,1)];cs=[(c,1)]
        if wb==src:bs.append((10*dst+b%10,v))
        if wc==dst:cs.append((10*src+c%10,-v))
        for (u,y),(w,z) in product(bs,cs):
            if not allowed((a,u,w,e),order):
                put(r,(a,u,w,e),x*y*z,p)
    return r

def uniform_col(col,p,order):
    R={}
    for (a,b,c,e),v in col.items():
        wb=b//10;wc=c//10
        if e==0 and wb==wc:
            bb,cc=b%10,c%10
            if wb==1:
                for k in range(2,9):
                    put(R,(a,10*k+bb,10*k+cc,e),-v,p)
            else:put(R,(a,b,c,e),v,p)
        elif not allowed((a,b,c,e),order):
            put(R,(a,b,c,e),v,p)
    return R

def uniform_recover(W,wanted,p,OO):
    T=brent(W,p)
    keys=[11,12,21,22]
    M=[[T.get((10+i,a,10+j,0),0)for i,j in product((1,2),repeat=2)]for a in keys]
    A=[v+[int(i==j) for j in range(4)]for i,v in enumerate(M)]
    for j in range(4):
        k=next((k for k in range(j,4) if A[k][j]),None)
        if k is None:return
        A[j],A[k]=A[k],A[j]
        z=pow(A[j][j],-1,p);A[j]=[x*z%p for x in A[j]]
        for k in range(4):
            if k!=j and A[k][j]:
                z=A[k][j];A[k]=[(x-z*y)%p for x,y in zip(A[k],A[j])]
    inv=[v[4:]for v in A]
    Y=[]
    for a,b,c in W:
        bb={}
        for (u,e),v in b.items():
            j=keys.index(u)
            for i in range(4):put(bb,(keys[i],e),inv[i][j]*v,p)
        Y.append([a,bb,c])
    Z=collateral_flag(Y,p,OO)
    assert brent(Z,p)==wanted
    return Z,M

def trace_col(col,p):
    r={}
    for (a,b,c,e),v in col.items():
        if e==0:
            if b//10!=c//10:continue
            k=(a,b%10,c%10,e)
        else:k=(a,b,c,e)
        put(r,k,v,p)
    return r

def project_flag2(col,z,p,mode):
    # All old square blocks exact. Permit either whole off-diagonal width
    # rectangle at degree zero; the local 2x2 diagonal block kills u=(1,z),
    # and has trace zero, so the complete width residue is jointly nilpotent.
    r={}
    for (a,b,c,e),v in col.items():
        wb= b//10;wc=c//10
        localb=wb>=7;localc=wc>=7
        if e!=0:
            put(r,(a,b,c,e),v,p)
        elif localb and localc:
            b1=b%10;c1=c%10
            if z is None:
                if (wb,wc)!=(8,7):put(r,(a,b,c,e),v,p)
            else:
                t=(a,30+b1,30+c1)
                if (wb,wc)==(7,7):put(r,(*t,1),v,p)
                if (wb,wc)==(7,8):
                    put(r,(*t,1),z*v,p)
                    put(r,(*t,3),-z*v,p)
                if (wb,wc)==(8,7):put(r,(*t,2),v,p)
                if (wb,wc)==(8,8):
                    put(r,(*t,2),z*v,p)
                    put(r,(*t,3),v,p)
        elif localb==localc or mode!=int(localb):
            put(r,(a,b,c,e),v,p)
    return r

def nil_flag(W,wanted,p):
    # Return exact common strictly lower triangular coordinates or no success.
    T=brent(W,p)
    for k,v in wanted.items():put(T,k,-v,p)
    G={}
    for (a,b,c,e),v in T.items():
        if e<0:return
        m=G.setdefault((b,a%10,c%10),[[0]*8 for _ in range(8)])
        m[a//10-1][c//10-1]=v
    if not G:return W
    rows=list(x for m in G.values() for x in m)
    def rref(A):
        A=[v[:] for v in A]; n=len(A); r=0; piv=[]
        for j in range(len(A[0]) if n else 0):
            k=next((k for k in range(r,n) if A[k][j]),None)
            if k is None:continue
            A[r],A[k]=A[k],A[r]
            d=pow(A[r][j],-1,p);A[r]=[v*d%p for v in A[r]]
            for k in range(n):
                if k!=r and A[k][j]:
                    d=A[k][j];A[k]=[(x-d*y)%p for x,y in zip(A[k],A[r])]
            r+=1;piv.append(j)
            if r==n:break
        return A[:r],piv
    def null(A):
        R,P=rref(A)
        N=[]
        for j in range(8):
            if j in P:continue
            v=[0]*8;v[j]=1
            for r,k in enumerate(P):v[k]=-R[r][j]%p
            N.append(v)
        return N
    basis=[]
    while len(basis)<8:
        n=len(basis)
        for v in null(rows):
            if len(rref(basis+[v])[0])>len(basis):basis.append(v)
        if len(basis)==n:return
        dual=null(basis)
        rows=[[sum(v[i]*m[i][j] for i in range(8))%p for j in range(8)]for m in G.values()for v in dual]
    basis.reverse()
    U=[list(v)for v in zip(*basis)]
    inv,_=rref([v+[int(i==j) for j in range(8)]for i,v in enumerate(U)])
    inv=[v[8:] for v in inv]
    assert all(sum(inv[i][k]*U[k][j] for k in range(8))%p==int(i==j)for i,j in product(range(8),repeat=2))
    ans=[]
    for A,B,C in W:
        A1={};C1={}
        for (i,e),v in A.items():
            row,ph=divmod(i,10)
            for k in range(8):put(A1,(10*(k+1)+ph,e),inv[k][row-1]*v,p)
        for (i,e),v in C.items():
            row,ph=divmod(i,10)
            for k in range(8):put(C1,(10*(k+1)+ph,e),U[row-1][k]*v,p)
        ans.append([A1,B,C1])
    Z=collateral_flag(ans,p,list(range(1,9)))
    assert brent(Z,p)==wanted
    return Z

def run(p,maxcases,lower,gauges,reps,ext,flags,width,trace,allflags,phys,mixflags,minwidth,uniform,split):
    global OLD_N,LIDS,OIDS
    base,local=get_sources(split,p)
    OLD_N=len(base);NEW_N=len(local)
    LIDS=[10*i+j for i in range(split+1,9) for j in (1,2)]
    OIDS=[10*i+j for i in range(1,split+1) for j in (1,2)]
    X19=[tuple(mod(f,p) for f in t) for t in base]
    loc=[tuple(mod(f,p) for f in t) for t in local]
    st=tuple(10*i+j for i,j in product((1,2),repeat=2))
    SD=loc
    assert OLD_N+NEW_N==26
    rng=Random(857)
    wanted={(10*i+k,10*k+j,10*i+j,0):1 for i in range(1,9)for k,j in product((1,2),repeat=2)}
    n=0;c=0;single=[0,0];doubles=0;inter=0;full=[0,0];flcount=0;attempts=0;T=time.monotonic()
    for wc,i,j,z in product(range(minwidth,width),range(OLD_N),range(NEW_N),range(gauges)):
        A0,B0,C0=X19[i]
        e=val(B0);a=tuple(B0.get((k,e),0)for k in st)
        b=tuple(SD[j][1].get((k,0),0)for k in st)
        chart=match(a,b,p,rng,z)
        if chart is None:continue
        Y=X19+[tuple(f for f in t)for t in isog_local(loc,*chart,p,split)]
        arrows=[]
        if wc==1:arrows=[(7,8,1)]
        if wc==2:arrows=[(8,7,1)]
        if wc==3:arrows=[(7,8,1),(8,7,-1)]
        if wc>=4:
            ia,ib=1+((wc-4)//2)%6,7+((wc-4)//12)%2
            arrows=[(ia,ib,1)] if wc%2==0 else [(ib,ia,1)]
        if arrows:Y=wgauge(Y,arrows,p)
        A0,B0,C0=Y[i]
        if brent(Y,p)!=wanted:raise AssertionError
        A1,B1,C1=Y[OLD_N+j]
        assert a==tuple(B1.get((k,0),0)for k in st)
        ce=val(C0);B=shift(B0,-e);A=shift(A0,e+ce);C=shift(C0,-ce)
        # Merge (A + eps^s A1)⊗B⊗(C+eps^-s C1).
        g=val(A)+val(C)
        range_s=range(lower,g-lower+1)
        c0=gen(Y,i,OLD_N+j,0,lower,p);c1=gen(Y,i,OLD_N+j,1,lower,p)
        f0=solver(c0,p);f1=solver(c1,p)
        c+=1
        for s in range_s:
            R=target(B,A,shift(C1,-s),p)
            S=target(B,shift(A1,s),C,p)
            if (not R and not S):print('BOTH TRIVIAL',i,j,s,flush=True)
            n+=1
            Xf=f0(R); Yf=f1(S)
            single[0]+=Xf is not None;single[1]+=Yf is not None
            if Xf is None or Yf is None:continue
            doubles+=1
            for mode in (0,1):
              LR=(c0,c1)[mode]
              rhs=(R,S)[mode]
              rhs2=(S,R)[mode]
              for rep in range(reps):
                chosen=(Xf,Yf)[mode] if not rep else solver(LR,p,randomize=rng)(rhs)
                assert chosen is not None
                W0=update(Y,chosen,p)
                # Full opposite-leg solve first; forbids fewer moves than diagonal cancellation.
                if ext:
                    other=(0,2)[mode]
                    W=full_pair(getmerge(W0,i,j,A,B,C,A1,C1,s,p),OIDS+LIDS,other,lower,p)
                    full[mode]+=1
                    if W is not None:
                        assert brent(W,p)==wanted
                        print('WIN full',i,j,s,chart,mode,rep,arrows,flush=True)
                        return W
                D=gen_second(W0,i,OLD_N+j,1-mode,lower,p,extend=ext)
                alt=solver(D,p)(rhs2)
                if alt is not None:
                    inter+=1
                    W=getmerge(update(W0,alt,p),i,j,A,B,C,A1,C1,s,p)
                    assert brent(W,p)==wanted
                    print('WIN joint',json.dumps({'p':p,'charts':c,'tests':n,'i':i,'j':j,'e':s,'chart':chart,'X':chosen,'Y':alt,'arrows':arrows}),flush=True)
                    return W
                if trace:
                    DD=[(key,trace_col(col,p)) for key,col in D]
                    tx=solver(DD,p)(trace_col(rhs2,p))
                    if tx is not None:
                        Z=nil_flag(getmerge(update(W0,tx,p),i,j,A,B,C,A1,C1,s,p),wanted,p)
                        if Z is not None:
                            print('WIN nilpotent',i,j,s,chart,arrows,flush=True)
                            return Z
                    if allflags and tx is not None:
                        for flip in (0,1):
                            for slope in list(range(p))+[None]:
                                F=[(key,project_flag2(col,slope,p,flip)) for key,col in D]
                                zz=solver(F,p)(project_flag2(rhs2,slope,p,flip))
                                attempts+=1
                                if zz is None:continue
                                Z=nil_flag(getmerge(update(W0,zz,p),i,j,A,B,C,A1,C1,s,p),wanted,p)
                                assert Z is not None
                                print('WIN all flags',i,j,s,chart,arrows,flip,slope,flush=True)
                                return Z
                if mixflags and trace and tx is not None:
                    # An endomorphism with nonzero diagonal entries in the native chart
                    # can still be strictly triangular in a width flag mixing the two blocks.
                    pp=list(product(range(1,7),(7,8),(1,-1),range(2)))
                    if mixflags<len(pp):rng.shuffle(pp)
                    for ox,nx,v,sw in pp[:mixflags]:
                        OO=[k for k in range(1,9) if k not in (ox,nx)]+([nx,ox] if sw else [ox,nx])
                        order={w:i for i,w in enumerate(OO)}
                        M=[(key,mixed_col(col,nx,ox,v,order,p))for key,col in D]
                        zz=solver(M,p)(mixed_col(rhs2,nx,ox,v,order,p))
                        attempts+=1
                        if zz is None:continue
                        W=wgauge(getmerge(update(W0,zz,p),i,j,A,B,C,A1,C1,s,p),[(nx,ox,v)],p)
                        W=collateral_flag(W,p,OO)
                        assert brent(W,p)==wanted
                        print('WIN mixed triangular',i,j,s,chart,arrows,ox,nx,v,OO,flush=True)
                        return W
                for tt in range(uniform):
                    OO=list(range(1,9))
                    if tt>=1:rng.shuffle(OO)
                    order={w:i for i,w in enumerate(OO)}
                    DD=[(key,uniform_col(col,p,order))for key,col in D]
                    RR=uniform_col(rhs2,p,order)
                    for jj in range(3):
                        sol=solver(DD,p,randomize=rng if jj else None)(RR)
                        attempts+=1
                        if sol is None:break
                        q=uniform_recover(getmerge(update(W0,sol,p),i,j,A,B,C,A1,C1,s,p),wanted,p,OO)
                        if q is not None:
                            Z,M=q
                            print('WIN uniform',i,j,s,chart,arrows,OO,M,flush=True)
                            return Z
                for flag in range(flags):
                    O=list(range(1,7));N=[7,8]
                    if flag>=2:rng.shuffle(O)
                    if flag%2:N.reverse()
                    order={nu:x for x,nu in enumerate(O+N)}
                    up,vp=0,0
                    if phys:
                        if flag<9:up,vp=list(product((-9,0,9),repeat=2))[flag]
                        else:up,vp=rng.choices((-16,-8,-3,-1,0,1,3,8,16),k=2)
                    Tasc=[(key,{k:v for k,v in col.items() if not allowed(k,order,up,vp)}) for key,col in D]
                    alt=solver(Tasc,p)({k:v for k,v in rhs2.items() if not allowed(k,order,up,vp)})
                    flcount+=1
                    if alt is None:continue
                    W=getmerge(update(W0,alt,p),i,j,A,B,C,A1,C1,s,p)
                    W=collateral_flag(W,p,O+N,up,vp)
                    assert brent(W,p)==wanted
                    print('WIN triangular',json.dumps({'p':p,'charts':c,'tests':n,'i':i,'j':j,'e':s,'chart':chart,'X':chosen,'Y':alt,'order':O+N,'arrows':arrows,'phys':[up,vp]}),flush=True)
                    return W
        if c%10==0:print('at',c,n,single,doubles,inter,full,'flcount',flcount,'direction-tests',attempts,'seconds',time.monotonic()-T,flush=True)
        if c>=maxcases:break
    print('FINAL',p,lower,gauges,reps,ext,width,c,n,single,doubles,inter,full,'flcount',flcount,'direction-tests',attempts,'seconds',time.monotonic()-T,flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--p',type=int,default=101)
    a.add_argument('--limit',type=int,default=180)
    a.add_argument('--lower',type=int,default=-3)
    a.add_argument('--gauges',type=int,default=1)
    a.add_argument('--reps',type=int,default=5)
    a.add_argument('--extended',action='store_true')
    a.add_argument('--flags',type=int,default=0)
    a.add_argument('--width',type=int,default=1)
    a.add_argument('--trace',action='store_true')
    a.add_argument('--allflags',action='store_true')
    a.add_argument('--phys',action='store_true')
    a.add_argument('--mixflags',type=int,default=0)
    a.add_argument('--minwidth',type=int,default=0)
    a.add_argument('--uniform',type=int,default=0)
    a.add_argument("--split",type=int,default=6)
    w=a.parse_args()
    X=run(w.p,w.limit,w.lower,w.gauges,w.reps,w.extended,w.flags,w.width,w.trace,w.allflags,w.phys,w.mixflags,w.minwidth,w.uniform,w.split)
    if X:
        from pathlib import Path
        Path(f'F857-width8-WIN-{w.p}.json').write_text(json.dumps([[[[i,e,x]for (i,e),x in f.items()]for f in t]for t in X])+'\n')
