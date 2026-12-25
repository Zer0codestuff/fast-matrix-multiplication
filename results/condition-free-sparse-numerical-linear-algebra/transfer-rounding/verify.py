from fractions import Fraction as F
import itertools as it, math, random, json
from collections import defaultdict, Counter
rng=random.Random(652139)
stats=Counter()
def dot(a,b): return sum((x*y for x,y in zip(a,b)),F(0))
def sgn(x): return (x>0)-(x<0)
def pow2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def fl(x):
    x=abs(x); assert x
    e=x.numerator.bit_length()-x.denominator.bit_length()
    return e if x>=pow2(e) else e-1
def rnd(x,q,mode):
    if not x:return F(0)
    h=pow2(fl(x)-q+1); z=x/h; a=z.numerator//z.denominator
    if mode=='nearest':
        f=z-a
        if f>F(1,2) or (f==F(1,2) and a%2): a+=1
    elif mode=='up' or (mode=='zero' and x<0):
        if z!=a:a+=1
    return a*h
def gs(B):
    U=[]; N=[]; MU=[]
    for b in B:
        u=list(map(F,b)); row=[]
        for p,n in zip(U,N):
            c=dot(b,p)/n; row.append(c); u=[x-c*y for x,y in zip(u,p)]
        assert dot(u,u)>0
        U.append(u); N.append(dot(u,u)); MU.append(row)
    return U,N,MU
def lll(B):
    B=[list(map(F,b)) for b in B]; k=1
    while k<len(B):
        U,N,MU=gs(B)
        for j in range(k-1,-1,-1):
            t=round(MU[k][j])
            if t:
                B[k]=[x-t*y for x,y in zip(B[k],B[j])]
                U,N,MU=gs(B)
        if N[k] >= (F(3,4)-MU[k][k-1]**2)*N[k-1]:
            k+=1
        else:
            B[k],B[k-1]=B[k-1],B[k]; k=max(1,k-1)
    return B[0]
def lin(A,b):
    n=len(A)
    M=[list(map(F,row))+[F(x)] for row,x in zip(A,b)]
    for j in range(n):
        k=next((k for k in range(j,n) if M[k][j]),None)
        if k is None:return None
        M[j],M[k]=M[k],M[j]; t=M[j][j]; M[j]=[x/t for x in M[j]]
        for k in range(n):
            if k!=j:
                t=M[k][j]; M[k]=[x-t*y for x,y in zip(M[k],M[j])]
    return [row[-1] for row in M]
def proj(v,P):
    if not P:return list(map(F,v))
    c=lin([[dot(p,q) for q in P] for p in P],[dot(p,v) for p in P]); assert c is not None
    return [x-sum((a*p[i] for a,p in zip(c,P)),F(0)) for i,x in enumerate(v)]
def tiers(v,M,eta):
    P=[]; C=[]; d=len(v)
    for _ in range(d):
        u=proj(v,P); m=max(map(abs,u))
        if not m:break
        t=[x/m for x in u]
        Q=math.ceil(16*(d+1)*2**d*M/eta); delta=F(1,Q**(d+1))
        B=[[F(int(i==j)) for j in range(d+1)] for i in range(d)]
        B.append([-x for x in t]+[delta])
        # Exact LLL is only a finite fixture substitute for imported fast fixed-d reduction.
        a=lll(B); q0=a[-1]/delta
        assert q0.denominator==1 and q0
        if q0<0:a=[-x for x in a];q0=-q0
        p=[x+q0*y for x,y in zip(a,t)]
        assert all(x.denominator==1 for x in p)
        p=list(map(int,p))
        assert max(abs(F(x)-q0*y) for x,y in zip(p,t))<=eta/M
        assert any(proj(p,P)); P.append(p); C.append(m/q0)
        stats['certified_tiers']+=1
    return list(zip(P,C))
def lead(L,y):
    for p,c in L:
        a=dot(p,y)
        if a:return a*c
    return F(0)
def compress(v,M):
    L=tiers(v,M,F(1,16))
    R=3+2*M*max((max(map(abs,p)) for p,c in L),default=0)
    return [sum((p[j]*R**(len(L)-1-i) for i,(p,c) in enumerate(L)),0) for j in range(len(v))]
def mm(A,B):return [[dot(a,b) for b in zip(*B)] for a in A]
def mv(A,v):return [dot(a,v) for a in A]
def I(d):return [[int(i==j) for j in range(d)] for i in range(d)]
def build(mats,l,r):
    if r-l==1:return (l,r,mats[l],None,None)
    m=(l+r)//2; L=build(mats,l,m); R=build(mats,m,r)
    return (l,r,mm(R[2],L[2]),L,R)
def forms(node, rows):
    l,r,P,L,R=node
    if not L:return [mm([y],P)[0] for y in rows[l]]
    return forms(L,rows)+[mm([y],L[2])[0] for y in forms(R,rows)]
def cap(node,rows):
    return int(max(2,max(sum(map(abs,y)) for y in forms(node, rows))))
def prune(l):
    out=[]
    for p,c in l:
        if any(proj(p,[x for x,z in out])): out.append((p,c))
        else:stats['pruned_tiers']+=1
    return out
def chain_test(mats,v,rows,q):
    N=len(mats); d=len(v); root=build(mats,0,N)
    eta=pow2(-q-20); err=pow2(-q-8); scaleq=q+30
    exact=[]; z=v
    for A,rr in zip(mats,rows):
        z=mv(A,z); exact.append([dot(a,z) for a in rr])
    approx={}
    def rec(node,ls,T):
        l,r,P,L,R=node
        M=cap(node,rows); new=[]
        if ls is None:
            new=tiers(v,M,eta)
        else:
            for p,c in ls:
                for pp,cc in tiers(mv(T,p),M,eta):
                    new.append((pp,rnd(c*cc,scaleq,'nearest')))
        new=prune(new)
        if not L:
            vals=[lead(new,mm([y],P)[0]) for y in rows[l]]
            for a,b in zip(vals,exact[l]):
                assert sgn(a)==sgn(b)
                assert abs(a-b)<=err*abs(b)/8
                stats['transfer_relative_forms']+=1
            approx[l]=vals
        else:
            rec(L,new,I(d)); rec(R,new,L[2])
    rec(root,None,None)
    for mode in ('nearest','up','down','zero'):
        pending={}; done={}
        for i,(x,y) in enumerate(exact):
            if y==0:stats['undefined_ratios']+=1;continue
            val=x/y
            if not x:done[i]=F(0);continue
            a,b=approx[i]; val0=a/b
            lo,hi=sorted([val0/(1+err),val0/(1-err)])
            assert lo<=val<=hi
            rl,rh=rnd(lo,q,mode),rnd(hi,q,mode)
            if rl==rh:done[i]=rl;continue
            t=(rl+rh)/2 if mode=='nearest' else (rh if mode=='down' or (mode=='zero' and val>0) else rl)
            assert t
            e=fl(t)-q-1; m=t/pow2(e);assert m.denominator==1
            pending[i]=(int(m),e,t,rl,rh)
            stats['ambiguous_thresholds']+=1
        def second(node,ids,rep=None,anchor=None,T=None):
            if not ids:return
            l,r,P,L,R=node
            # Deliberately use narrower bands in small fixtures to exercise
            # actual reanchoring; proof uses a larger bound for group count.
            M=cap(node,rows); width=max(4,4*(M.bit_length()+q))
            ordered=sorted(ids,key=lambda i:pending[i][1]); groups=[]
            for i in ordered:
                if not groups or pending[i][1]-pending[groups[-1][0]][1]>width:groups.append([])
                groups[-1].append(i)
            for ids1 in groups:
                a=pending[ids1[0]][1]; B=2*M*max(abs(pending[i][0])*2**(pending[i][1]-a) for i in ids1)+2*M
                if rep is None:zz=list(v)+[x*pow2(a) for x in v]
                else:
                    assert a>=anchor
                    zz=mv(T,rep[:d])+[x*pow2(a-anchor) for x in mv(T,rep[d:])]
                    if a!=anchor:stats['nontrivial_reanchors']+=1
                yy=compress(zz,B);stats['sign_groups']+=1
                if not L:
                    for i in ids1:
                        m,e,t,rl,rh=pending[i]
                        xrow,yrow=[mm([y],P)[0] for y in rows[i]]
                        f=xrow+[-m*2**(e-a)*x for x in yrow]
                        c=sgn(dot(f,yy)); x,y=exact[i]
                        assert c==sgn(x-t*y);c*=sgn(y)
                        done[i]=rl if c<0 else rh if c>0 else rnd(t,q,mode)
                        stats['exact_comparison_signs']+=1
                        if c==0:stats['exact_threshold_ties']+=1
                else:
                    second(L,[i for i in ids1 if i<L[1]],yy,a,I(d))
                    second(R,[i for i in ids1 if i>=R[0]],yy,a,L[2])
        second(root,list(pending))
        for i,z in done.items():
            assert z==rnd(exact[i][0]/exact[i][1],q,mode);stats['correct_roundings']+=1
# Exact compressed tier properties, long hidden cancellation.
for j in range(10):
    v=[F(2**(180+j*13)+1),F(2*2**(180+j*13)-3),F(-2**(180+j*13)+5)]
    L=tiers(v,6,F(1,32))
    for y in it.product(range(-3,4),repeat=3):
        if sum(map(abs,y))<=6:
            a=lead(L,y);b=dot(v,y)
            assert sgn(a)==sgn(b) and abs(a-b)<=F(1,16)*abs(b)
            stats['bounded_form_controls']+=1
# Small genuine transfer trees, including singular matrices, exact ratios/ties.
for _ in range(9):
    n=5; mats=[[[rng.randint(-2,2) for j in range(3)] for i in range(3)] for t in range(n)]
    v=[F(rng.randint(-6,6),rng.randint(1,7)) for j in range(3)]
    rows=[[[rng.randint(-1,1) for i in range(3)] for j in range(2)] for t in range(n)]
    chain_test(mats,v,rows,4)
# Exact dyadic boundary ties at greatly separated scales, with parent anchor changes.
for e in (110,210):
    v=[F(17)*pow2(e),F(17,16),F(1)]
    mats=[I(3)]*4
    rows=[[[1,0,0],[0,0,1]],[[0,1,0],[0,0,1]],[[1,0,0],[0,0,1]],[[0,1,0],[0,0,1]]]
    chain_test(mats,v,rows,4)
# Non-tie exact comparisons and reanchor within one parent's band:
for sg in (-1,1):
    v=[F(17)*pow2(10)+sg*pow2(-60),F(17,16)+sg*pow2(-60),F(1)]
    mats=[I(3)]*4
    rows=[[[1,0,0],[0,0,1]],[[1,0,0],[0,0,1]],[[0,1,0],[0,0,1]],[[0,1,0],[0,0,1]]]
    chain_test(mats,v,rows,4)
# Transform linearly independent tiers into the same actual direction.
v=[F(2**180+1),F(2*2**180-3),F(-2**180+5)]
mats=[I(3),I(3),[[1,1,1],[1,1,1],[1,1,1]],I(3)]
rows=[[[2,-1,0],[0,0,1]],[[1,0,1],[0,1,0]],[[1,0,0],[0,1,0]],[[1,0,0],[0,0,1]]]
chain_test(mats,v,rows,4)
assert stats['nontrivial_reanchors']>0 and stats['exact_comparison_signs']>stats['exact_threshold_ties']
def det(A):
    A=[list(map(F,r)) for r in A]; n=len(A); z=F(1)
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return F(0)
        if i!=j:A[i],A[j]=A[j],A[i];z=-z
        u=A[j][j];z*=u
        for i in range(j+1,n):
            c=A[i][j]/u
            for k in range(j+1,n):A[i][k]-=c*A[j][k]
            A[i][j]=0
    return z
def marked(A,b,k):
    n=len(A); ops=[];live=[]
    for r in range(n):
        for j in range(n):
            if max(0,j-k)==r:
                ops.append(('intro',j,tuple(live)));live.append(j)
        ops.append(('row',r,tuple(live)))
        for j in list(live):
            if min(n-1,j+k)==r:
                ops.append(('retire',j,tuple(live)));live.remove(j)
    def trans(op,st,mark=False):
        typ,i,L=op; x,flag=st
        if typ=='intro':
            return [((x+(2 if mark else 0,),flag),(-1)**(n-i) if mark else 1)]
        if typ=='retire':
            j=L.index(i);return [((x[:j]+x[j+1:],flag),1)] if x[j] else []
        out=[]
        for j,c in enumerate(L):
            if not x[j]:
                val=A[i][c]*(-1)**(sum(t==1 for t in x[j+1:])+flag)
                if val:out.append(((x[:j]+(1,)+x[j+1:],flag),val))
        if not flag and b[i]:out.append(((x,1),b[i]))
        return out
    def push(D,op,mark=False):
        E=defaultdict(int)
        for st,v in D.items():
            for st2,c in trans(op,st,mark): E[st2]+=c*v
        return E
    pref=[{((),0):1}]
    for op in ops:pref.append(push(pref[-1],op))
    suf=[None]*(len(ops)+1);suf[-1]={((),1):1}
    for t in range(len(ops)-1,-1,-1):
        op=ops[t];D={}
        for x in it.product(range(3),repeat=len(op[2])):
            for f in (0,1):
                st=(x,f);y=sum(c*suf[t+1].get(z,0) for z,c in trans(op,st))
                if y:D[st]=y
        suf[t]=D
    vals=[0]*n
    for t,op in enumerate(ops):
        if op[0]=='intro':
            E=push(pref[t],op,True)
            vals[op[1]]=sum(c*suf[t+1].get(z,0) for z,c in E.items())
    return pref[-1].get(((),0),0), vals
for k in range(3):
    for n in range(1,8):
        for _ in range(5):
            A=[[rng.randint(-2,2) if abs(i-j)<=k else 0 for j in range(n)] for i in range(n)]
            b=[rng.randint(-3,3) for i in range(n)]
            D,v=marked(A,b,k);assert D==det(A)
            stats['exact_banded_determinants']+=1
            for j in range(n):
                C=[r[:] for r in A]
                for i in range(n):C[i][j]=b[i]
                assert -v[j]==det(C)
                stats['exact_marker_numerators']+=1
                if D:
                    x=lin(A,b);assert F(-v[j],D)==x[j]
                    stats['exact_banded_coordinates']+=1
print(json.dumps(dict(sorted(stats.items())),sort_keys=True,indent=2))
