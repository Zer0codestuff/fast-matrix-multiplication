"""Equality-orbit certificate for five cuts; arithmetic in Q(m), m=d-6."""
from collections import Counter, defaultdict
from functools import lru_cache as memo
from itertools import product
import json,sys
from pathlib import Path
from sympy import QQ
from sympy.polys.fields import field
from five_cut_transport import get_seed,labels,symbolic,cut_recipe,construct_prefix,construct

HERE=Path(__file__).resolve().parent
K,m=field('m',QQ); zero=K.zero; one=K.one; t=m+4
fixed=tuple(range(6)); L=5; X=-1


def vs(*v):return sorted({q for q in v if q>=6})


def collapse(v):
    z={}
    return tuple(q if q<6 else z.setdefault(q,6+len(z)) for q in v)


def virtual_sum(B,F):
    a=vs(*B); zz=max(a,default=5)+1
    return sum(map(F,fixed+tuple(a)),zero)+(m-len(a))*F(zz)


def ord_sum(B,F):
    a=vs(*B); zz=max(a,default=5)+1
    return sum(map(F,a),zero)+(m-len(a))*F(zz)


class Square:
    def __init__(self,a,b,c,e):
        def S(u,v):return int(u==v)-int(u==L and v!=L)
        def T(u,v):return int(u==v)+int(u!=L and v==L)
        def P(i,u):
            if a==0:return S(u,b) if i==0 else 0
            return (-1 if i else 1)*T(u,b)
        def Q(i,u):
            if c==0:return T(u,e)
            return -S(u,e) if i==1 else 0
        self.coord=(b,e)
        self.P,self.Q=P,Q
        self.g=(self.x(0,0,0)+self.x(1,0,1)+self.x(2,1,0)+self.x(3,1,1))/3

    @memo(None)
    def x(self,k,i,j):
        a,b=divmod(k,2);P,Q=self.P,self.Q
        if i!=X and j!=X:return (1-2*b)*P(a,i)*Q(b,j)*one
        # All scalar subsums here are equality-orbit sums, including the
        # exceptional diagonal basis change at L.
        if i!=X:return virtual_sum(self.coord,lambda u:self.x(2*a,i,u)+self.x(2*a+1,i,u))/(2*t)
        if j!=X:return virtual_sum(self.coord,lambda u:self.x(b,u,j)+self.x(2+b,u,j))/(2*t)
        # For a fixed signed block the two sums factor, or the equivalent
        # nested virtual sums can be used.
        return (sum((virtual_sum(self.coord,lambda u:P(e,u)) for e in range(2)),zero)
                *sum(((-1)**e*virtual_sum(self.coord,lambda u:Q(e,u)) for e in range(2)),zero))/(4*t*t)

    @memo(None)
    def rho(self,i):
        return self.x(0,i,i)+self.x(2,i,i) if i!=X else virtual_sum(self.coord,self.rho)/t

    @memo(None)
    def C(self,a,i):
        if i!=X: return self.x(2+a,i,i)+(-1)**a*self.g
        if a:return -self.g-self.x(1,X,X)-self.rho(X)
        return virtual_sum(self.coord,lambda u:self.C(0,u)+self.C(1,u))/t-self.C(1,X)

    @memo(None)
    def y(self,k,i,j):
        x=self.x(k,i,j)
        if k==0:return x-self.rho(i)+self.C(0,j)
        if k==1:return x+self.rho(i)+self.C(1,j)
        return x-self.C(k-2,j)

    @memo(None)
    def H(self,k,i,j):
        return (virtual_sum(self.coord+(i,j),lambda u:self.y(k,j,u)+self.y(k,u,i))-t*(self.y(k,j,X)+self.y(k,X,i)))/2

    def f(self,typ,V,slot,z):
        y,H,g=self.y,self.H,self.g
        if typ=='bulk_y':
            i,j=V;return y(slot,i,j)
        if typ in ('triangle','triangle_cube'):
            i,j,k=V;b=slot;a,c=(2,1) if b==0 else (1,2)
            sign=1 if b==0 else -1
            w=-t if X in V else one
            if typ=='triangle_cube':f=y(b,i,j)+y(b,j,k)+y(b,k,i)
            elif z==0:f=y(a,j,k)+y(c,k,i)-y(b,i,j)
            elif z==1:f=y(a,i,j)+y(c,j,k)-y(b,k,i)
            else:f=y(a,k,i)+y(c,i,j)-y(b,j,k)
            # Gauge: absorb the whole scalar into factor 0. This agrees as
            # a tensor with the pinned code, and makes cubes equivariant.
            return (w*sign if z==0 else one)*f
        if typ=='edge':
            i,j=V;a,b,c,d=(y(k,i,j) for k in range(4));ap,bp,cp,dp=(y(k,j,i) for k in range(4))
            ui,uj=y(1,i,i)+g,y(1,j,j)+g;pi=b+cp-g
            if (i,j)==(0,1):slot=(0,1,2,6,7,8)[slot]
            rr,ss=divmod(slot,3)
            tp=((-c-d,b+d,2*(dp+g-H(3,i,j))), (c+d,pi,bp+dp+a+c+ui),
                (a+c,2*(ap+g-H(0,i,j)),a+b),(-a-c,ap+bp+c+d+uj,pi))[rr]
            return tp[(ss+z)%3]
        if typ=='boundary':
            i,=V;a0,c0,d0=(y(b,X,X) for b in (0,2,3));line=2*t/(t+2)*(c0+g);k=(t+2)/2
            a,b,c,d=(y(j,i,X) for j in range(4));ap,bp,cp,dp=(y(j,X,i) for j in range(4))
            a,b,c=a-d,b+d,c+d;ap,bp,cp,dp=ap+d,bp-d,cp-d,dp+d
            p,r=H(0,i,X)+d,H(3,i,X)+d;pp,rp=H(0,X,i)-d,H(3,X,i)-d
            u=y(1,i,i)+g;tail=2*bp+2*b+line-3*g+u
            if slot>=24:
                x=ap+a+(t*a0+g)/(t+1) if slot==24 else dp+(t*d0+g)/(t+1)
                return (t*(t+1)*(-1)**(slot-24) if z==0 else one)*x
            rr,ss=divmod(slot,3)
            tp=((2*(r-b)-line,c,b), (2*(ap+g-p),a+b,a+c), (2*(rp-g),cp+dp,bp+dp),
                (2*(bp-pp)+line,ap+bp,ap+cp),(bp+c-g,b-ap-g,tail+cp-a),
                (cp+b-g,tail+c-dp,bp-g), (k*b-ap+(k-1)*(cp-a0)-g,a-bp-line/2+g,ap-c+g),
                (k*bp+(k-1)*(c-d0)-g,cp-g,dp-b-line/2+g))[rr]
            return ((-t,-t,-t,-t,-t,t,2*t,2*t)[rr] if z==0 else one)*tp[(ss+z)%3]
        if typ=='center':
            x,yy,zz = y(0,X,X)-g,y(3,X,X)-g,y(2,X,X)+g
            p,r=H(0,X,X),H(3,X,X);h=(t+1)/(t+2)
            a=t*t*(8*t*t+10*t+1)/(3*(t+1)**2);b=2*t*t/(t+1)
            u=-t*t/(3*(t+1))*(12*g+(4*t*t+5*t+2)*zz)
            if slot<6:
                rr,ss=divmod(slot,3);q=((u+a*x+b*p,x,x+h*zz),(-u-a*yy-b*r,yy+h*zz,yy))[rr]
                return (-t if z==0 else one)*q[(ss+z)%3]
            i,j=((-1,-1),(-1,1),(1,-1),(1,1))[slot-6]
            f=3*g+(2*t*t+t+1)/(3*(t+2))*zz+i*(x-yy)+j*((1+1/h)*(x+yy)+2*zz)
            return (-i*j*t**3/8 if z==0 else one)*f
        raise ValueError(typ)


@memo(None)
def form(a,b,c,e):return Square(a,b,c,e)


def decode(u,x=6):
    typ,V,(k,)=u
    def v(e):return X if e=='X' else L if e=='L' else int(e[1]) if e[0]=='f' else x+int(e[1])
    return typ,tuple(map(v,V)),k


def ren_term(tag,h):
    T,V,k=tag
    return T,tuple(h(q) for q in V),k


def canonical(T,u,v):
    z=collapse(T[1]+(u[1],v[1]));return (T[0],z[:-2],T[2]),(u[0],z[-2]),(v[0],z[-1])


def inverse(A):
    n=len(A);assert all(len(Q)==n for Q in A)
    M=[list(r)+[one if i==j else zero for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n) if M[j][i]);M[k],M[i]=M[i],M[k]
        u=M[i][i];M[i]=[q/u for q in M[i]]
        for j in range(n):
            if j==i:continue
            v=M[j][i]
            if v:M[j]=[q-v*r for q,r in zip(M[j],M[i])]
    return [A[n:] for A in M]


def dot(x,y):return sum((a*b for a,b in zip(x,y) if a and b),zero)


def mv(A,x):return [dot(q,x) for q in A]


# Deleted coordinates in original, pre-cut basis (not shrinking indices).
DELETIONS=[((1,2),'row'),((0,2),'col'),((1,3),'row'),((0,3),'col'),((1,0),'row')]


class Cut:
    def __init__(self,h,seed):
        self.h=h;self.g=h-1;self.coord,mode=DELETIONS[h-1];self.row=(mode=='row');self.y=0 if self.row else 2
        self.p=[decode(z) for z in sorted(seed) if 'v0' not in z[1]]
        self.a=[z for z in sorted(seed) if 'v0' in z[1]]
        assert len(self.p)==12 and len(self.a)==2
        F=self.fixed=[(k,i) for k in range(2) for i in fixed]
        B=[(k,6) for k in range(2)];v0=[decode(q,6) for q in self.a]; v1=[decode(q,7) for q in self.a]
        A=[[self.kappa(p,q) for q in F] for p in self.p]
        T=[[self.kappa(p,q) for q in B] for p in self.p]
        D=[[self.kappa(p,q) for q in F] for p in v0]
        E=[[self.kappa(p,q) for q in B] for p in v0]
        N=[[self.kappa(p,q) for q in B] for p in v1]
        u=[[*x,*(m*y for y in z)] for x,z in zip(A,T)]+[[*x,*(y+(m-1)*w for y,w in zip(r,s))] for x,r,s in zip(D,E,N)]
        w=[[a-b for a,b in zip(x,y)] for x,y in zip(E,N)]
        self.UI=inverse(u);self.DI=inverse(w)
        for A,B in ((u,self.UI),(w,self.DI)):
            C=list(zip(*B));assert all(dot(r,c)==int(i==j) for i,r in enumerate(A) for j,c in enumerate(C))
        self.blocks=(u,w)

    def kappa(self,p,q):
        return co(self.g,self.y,p,self.coord,q) if self.row else co(self.g,self.y,p,q,self.coord)

    @memo(None)
    def bridge(self,u,v):
        def target(j):return tuple(co(self.g,self.y,decode(q,j),u,v) for q in self.a)
        known=tuple(vs(u[1],v[1]));b=max(known,default=5)+1
        tv={j:target(j) for j in (*known,b)}
        avg=[(sum((tv[j][i] for j in known),zero)+(m-len(known))*tv[b][i])/m for i in range(2)]
        Z=mv(self.UI,[co(self.g,self.y,p,u,v) for p in self.p]+avg)
        XX={j:tuple(z+a for z,a in zip(mv(self.DI,[a-b for a,b in zip(w,avg)]),Z[-2:])) for j,w in tv.items()}
        return tuple(Z[:12]),XX,b

    def transform(self,z,p,u,v):
        # For surviving coordinates only. Direct factor just restricts.
        x=co(self.g,z,p,u,v)
        if z!=self.y:return x
        a,b,c=canonical(('dummy',(),0),u,v);fixed_x,by_act,bucket=self.bridge(b,c)
        # canonical(u,v) uses first appearance, not sorted order.
        order=list(dict.fromkeys(i for i in (u[1],v[1]) if i>=6));rename={i:j for j,i in enumerate(order,6)}
        d=dot([self.kappa(p,q) for q in self.fixed],fixed_x)
        js=vs(*p[1],u[1],v[1]);extra=max(js,default=5)+1
        def f(j):return dot([self.kappa(p,(k,j)) for k in range(2)],by_act[rename.get(j,bucket)])
        return x-d-sum(map(f,js),zero)-(m-len(js))*f(extra)


cuts=[]


def co(s,z,tag,u,v):
    W,x,y=canonical(tag,u,v)
    return raw(s,z,W,x,y)


@memo(None)
def raw(s,z,tag,u,v):
    if not s:
        return form(*u,*v).f(*tag,z)
    return cuts[s-1].transform(z,tag,u,v)


def init(cut_n):
    S,_=get_seed()
    for i in range(cut_n):
        q=Cut(i+1,S[i]);cuts.append(q)
        print('symbolic cut',i+1, 'cached scalar entries',raw.cache_info(),flush=True)


def eval_at(q,M):return q.numer.evaluate(0,M)/q.denom.evaluate(0,M)


def row_options(z,s):
    remain=set((a,i) for a in range(2) for i in fixed)
    if z==0: remain.difference_update(x for x,_ in DELETIONS[:s])
    return sorted(remain)


def coords(tag,z,s):
    a=vs(*tag[1]);p=max(a,default=5)+1
    fixed0=row_options(z,s);fixed1=row_options((z+1)%3,s)
    for u in fixed0+[(k,i) for k in range(2) for i in (*a,p)]:
        for v in fixed1+[(k,i) for k in range(2) for i in (*a,p)]+([(0,p+1),(1,p+1)] if u[1]==p else []):
            yield u,v


def alltype():
    return sorted({symbolic(l,13) for l in labels(13)})


if __name__=='__main__':
    init(int(sys.argv[1]) if len(sys.argv)>1 else 5)


def verify_deaths(seed):
    from math import prod
    from sympy import Poly, symbols
    y=symbols('m');hist=Counter();rank=[];seen=set();evaluations=0
    for i,stage in enumerate(seed['stages'],start=1):
        n=0
        for tag,z,count in stage:
            tag=tuple((tuple(q) if isinstance(q,list) else q) for q in tag);term=decode(tag)
            assert tag not in seen;seen.add(tag)
            nvars=len(vs(*term[1]));k=prod(seed['d']-6-j for j in range(nvars));assert k%count==0
            q=k//count
            assert q==(3 if (nvars==3 and term[0]=='triangle_cube') else 1),(tag,q)
            for u,v in coords(term,z,i):
                delta=co(i,z,term,u,v); n+=1
                assert not delta,(i,tag,z,u,v,str(delta))
            hist[nvars]+=K(1)/q
        evaluations+=n
        print('zero stage',i,'orbits',len(stage),'symbolic coordinates',n,'cumulative orbit counts',{k:str(v) for k,v in sorted(hist.items())},flush=True)
        N=2*(m+6);R=(N**3+9*N*N+17*N+12)/3
        U=R-sum((v*prod(m-j for j in range(k)) for k,v in hist.items()),zero)
        rank.append(U)
    polys=set()
    for cut in cuts:
        for A in (*cut.blocks,cut.UI,cut.DI):
            for row in A:
                for x in row:
                    poly=Poly(x.denom.as_expr(),y,domain=QQ).monic()
                    polys.add(poly)
    polys=sorted(polys,key=lambda p:(p.degree(),str(p.as_expr())))
    pq=[(str(p.as_expr()),[str(k) for k in sorted(p.ground_roots())]) for p in polys]
    for p in polys:
        assert not any(x.q==1 and x>=7 for x in p.ground_roots()), p
    ans=dict(domain='all integers m>=7, d=m+6',rank_upper_bounds=[str(x) for x in rank],
             inverse_denominators=pq,exact_zero_coefficients=evaluations,unique_dead_orbits=len(seen),dead_orbits_by_ordinary_slots={k:str(v) for k,v in sorted(hist.items())})
    (HERE/'five-cut-symbolic-certificate.json').write_text(json.dumps(ans,indent=2));print(json.dumps(ans,indent=2),flush=True)
