"""Conservative rank price for the exact flag C-only one-defect chart."""
from functools import cache
from itertools import combinations
from math import comb

def r1(d):
    n=2*d
    return (n**3+9*n*n+17*n+12)//3+4*d*d+8*d-2

def score(d,widths,q):
    h,*W=widths;s=len(W);X=tuple(range(1,s+1))
    order=[(j,c)for j in X[:q] for c in (0,1)]
    order.extend((j,0)for j in (*X[q:],0,*(j for j in range(1,d)if j not in X)))
    order.extend((j,1)for j in (*X[q:],*(j for j in range(1,d)if j not in X),d))
    P0={i:{j for j,c in order[:w]if c==0}for i,w in zip(X,W)}
    Q0={i:{j for j,c in order[:w]if c==1 and j!=d}for i,w in zip(X,W)}
    act={i for i in X if P0[i]-{i}};m=len(act)
    if not m:return
    P={(i,j)for i in act for j in P0[i]}
    Q={(i,j)for i in act for j in Q0[i]}
    # Untouched 0 has diagonal P=0 from the pinned completion.
    PP={(i,i)for i in act if (i,i)in P}|{(0,0)}
    QQ={(i,i)for i in act if (i,i)in Q}
    A={(i,j)for i,j in P&Q if i!=j and j in act}
    f=[(i,j,k) for i in X for j in X for k in X if i<j and i<k and {(i,j),(j,k),(k,i)} <= A]
    e0={(i,j)for i,j in P if i!=j}
    e1={(i,j)for i,j in Q if i!=j}
    e2={(i,j)for i,j in e0 if (j,j)in PP}
    e3={(i,j)for i,j in e0 if (j,i)in Q and (j,j)in PP and (i,i)in QQ}
    old=int((2,3)in e2)+int((2,3)in e3);swap=2*(old==2)
    extra=m+2*(len(PP)-1+len(QQ));revive=3*m+2
    strong=d*(h+(h==2*d));D0=PP&QQ
    rebate=strong+len(e0)+len(e1)+len(e2)+len(e3)-old+swap+extra-revive+len(f)
    return dict(rank=r1(d)-rebate,rebate=rebate,profile=widths,s=s,arcs=sorted(A),diagonals=sorted(i for i,j in D0),Q_diagonals=sorted(i for i,j in QQ),P_diagonals=sorted(i for i,j in PP if i),faces=f,edge=list(map(len,(e0,e1,e2,e3))),gamma_overlap=old,gamma_swap=bool(swap),reported_revive=revive,cohort=strong,structural_extra=extra,paired_first=q)

@cache
def plan(d,widths,distinct=True,asymmetric=False):
    assert all(0<=w<=2*d for w in widths) and all(a>=b for a,b in zip(widths,widths[1:]))
    if not widths or widths[0]<6:return None
    best=None
    for s in range(3,min(d-2,len(widths)-1)+1):
        W=widths[:s+1]
        if distinct and len(set(W[1:]))<=1:continue
        for q in (range(s,-1,-1)if asymmetric else (s,)):
            R=score(d,W,q)
            if R and (best is None or R['rank']<best['rank']):best=R
    return best

@cache
def old_geometric(d,widths):
    from E35_lambda_ferrers_price import price as lambda_price
    W=widths+(0,)*(2*d+1-len(widths));assert len(W)==2*d+1
    old=r1(d);P=('full',)
    Z=lambda_price(d,W[::-1])
    if Z:
        cur=r1(d)-Z['rebate']
        if cur<old:old=cur;P=('lambda-Ferrers',Z['rebate'])
    for k,W0 in enumerate(W,1):
        if not W0:break
        for w in set(W):
            if w<=0 or w>W0:continue
            R=d*(w+int(w==2*d));a=r1(d)-R
            if a<old:old=a;P=('strong',k,w)
            for s in range(3,min(k-1,d-2,w//2)+1):
                p=min(d-s,w-2*s);co=R+s+s*p+s*int(p>0)
                c=r1(d)-co-4*s*(s-1)-s+2-2*comb(s,3)
                if c<old:old=c;P=('rectangle-face',k,w,s)
            for s in range(3,min(k//2,d-1,w//2)+1):
                R0=2*d*s+2*s*(s-1)*(s-2)+4*comb(s,3)+12*s*s-10*s-4
                a=r1(d)-R0
                if a<old:old=a;P=('paired-wide',k,w,s)
    return old,P

def guillotine(L,inner,all_widths,rows,cols):
    W=tuple(all_widths)+(0,)*max(0,rows-len(all_widths))
    nv=len(W)
    @cache
    def dp(i,k,j,l):
        if i>=k or j>=l:return 0
        lo=max(0,min(l,W[k-1])-j)
        if lo:return dp(i,k,j+lo,l)
        while k>i and W[i]>=l:i+=1
        if i==k:return 0
        if W[i]<=j:return L[tuple(sorted((inner,k-i,l-j)))]
        out=L[tuple(sorted((inner,k-i,l-j)))]
        for t in range(i+1,k):
            if W[t-1]!=W[t]:out=min(out,dp(i,t,j,l)+dp(t,k,j,l))
        for t in dict.fromkeys(W[i:k]):
            if j<t<l:out=min(out,dp(i,k,j,t)+dp(i,k,t,l))
        return out
    return dp(0,nv,0,cols)
