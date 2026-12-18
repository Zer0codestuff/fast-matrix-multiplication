"""Exact orbit proof for a seventh row restriction of the C26 family."""
from collections import Counter
from functools import lru_cache as memo
from itertools import product
import json,sys
from sympy import sympify,Poly,Symbol,factor
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,C,eval_at,canonical,fixed,vs,mv,dot,inverse_det
from C22_symbolic_ghost import psi,C_adjusted
from C22_symbolic_mine_A import as_tuple

@memo(None)
def token(T):
    z,U,r=T
    def repr(V):
        d={}
        return tuple('X' if t<0 else 'L' if t==5 else 'f'+str(t) if t<5 else 'v'+str(d.setdefault(t,len(d))) for t in V)
    q=min(repr(U[i:]+U[:i]) for i in range(3)) if z=='triangle_cube' else repr(U)
    return z,q,(r,)

def decode_pivot(k):
    if k[0]=='fresh':return k
    return decode(k)

def fresh_B(S,r=2):
    """B factor at the simple eigenvalue zero of the symbolic r=2 pencil."""
    from itertools import combinations
    from C22_symbolic_pencils import chart,det
    tags=[('boundary',(r,),k) for k in (14,16,15,23,0)];bs=[];hs=[]
    for ax in (2,0,1):
        data=[]
        for T in tags:
            H={}
            for u,v in coords(T,ax if ax!=1 else 2):
                for v0 in ([v] if ax!=1 else [v]+[(h,j) for h,j in product(range(2),fixed)]):
                    p=S.f(ax,T,u,v0)
                    if p:H[u,v0]=p
            data.append(H)
        H,L=chart(data);bs.append(H);hs.append(L)
    assert list(map(len,bs))==[2,4,4]
    U=[[[zero for _ in range(4)] for _ in range(4)] for _ in range(2)]
    for i in range(5):
        for (u,p),(v,q),(w,r0) in product(*(a[i].items() for a in hs)):U[u][v][w]+=p*q*r0
    A,N=U
    for cols in combinations(range(4),3):
        k=[(-1)**i*det([[N[j][l] for l in cols] for j in range(4) if j!=i]) for i in range(4)]
        if any(k):break
    assert any(k) and not any(dot(k,r) for r in zip(*N))
    H=[[p+q for p,q in zip(a,b)] for a,b in zip(A,N)];w=[dot(k,r) for r in zip(*H)];assert any(w)
    z={}
    for i,p in enumerate(w):
        if not p:continue
        for q,a in bs[2][i].items():
            c=z.get(q,zero)+a*p
            if c:z[q]=c
            elif q in z:del z[q]
    var=Symbol('m');v0=next(iter(z.values()));a,b=v0.as_expr().as_numer_denom();assert not any(x.is_Integer and x>=5 for t in (a,b) for x in Poly(t,var).ground_roots());
    return {k:x/v0 for k,x in z.items()}

class Prior:
    def __init__(self):
        d=14;L,R=basis_pivots(d,3);V=E_labels(d);self.G=[Joint([E_symbolic(V[i],d) for i in P],ax) for ax,P in [(0,L),(2,R)]];
        q=json.loads((C/'C-FMM-26-symbolic-A-kernel.json').read_text());self.W={as_tuple(p):K.from_expr(sympify(v)) for p,v in q['coeffs']};
        self.p=('edge',(1,4),4);self.w=self.W[token(self.p)];self.fresh_b={}
    @memo(None)
    def f(self,j,T,u,v):
        if T[0]=='fresh':
            assert j==1 and T==('fresh',(1,),0)
            _,u,v=canonical(('free',(),0),u,v);return self.fresh_b.get((u,v),zero)
        T,u,v=canonical(T,u,v)
        if j==1:return co(0,1,T,u,v)
        if j==2:return C_adjusted(self.G[1],T,u,v)
        r=self.G[0].linear(T,u,v);w=self.W.get(token(T),zero)
        if w:r-=w/self.w*self.G[0].linear(self.p,u,v)
        return r

class Seventh:
    def __init__(self,S,axis,piv):
        self.axis=axis;self.g=S;self.coord=(1,1) if axis==0 else (1,2)
        self.F=[(h,i) for h,i in product(range(2),fixed)];B=[(h,6) for h in range(2)];self.p=sorted(decode_pivot(k) for k,v in piv.items() if not any(isinstance(t,str) and t.startswith('v') for t in k[1]));self.a=sorted(k for k in piv if any(isinstance(t,str) and t.startswith('v') for t in k[1]));
        assert len(self.p)==len(self.F)==12 and len(self.a)==len(B)==2,(axis,len(self.p),len(self.a));assert all(piv[k]==1 for k in piv if k not in self.a)
        a0=[decode(q,6) for q in self.a];a1=[decode(q,7) for q in self.a]
        U=[[self.kappa(p,q) for q in self.F] for p in self.p]
        T=[[self.kappa(p,q) for q in B] for p in self.p]
        D=[[self.kappa(p,q) for q in self.F] for p in a0]
        E=[[self.kappa(p,q) for q in B] for p in a0]
        N=[[self.kappa(p,q) for q in B] for p in a1]
        self.U=[[*x,*(m*y for y in z)] for x,z in zip(U,T)]+[[*x,*(y+(m-1)*w for y,w in zip(r,s))] for x,r,s in zip(D,E,N)]
        self.V=[[a-b for a,b in zip(x,y)] for x,y in zip(E,N)];self.UI,self.det0=inverse_det(self.U);self.DI,self.det1=inverse_det(self.V)
    @memo(None)
    def kappa(self,T,v):
        return self.g.f(self.axis,T,self.coord,v)
    @memo(None)
    def bridge(self,u,v):
        n=tuple(vs(u[1],v[1]));b=max(n,default=5)+1
        vals={j:tuple(self.g.f(self.axis,decode(q,j),u,v) for q in self.a) for j in (*n,b)}
        avg=[(sum((vals[j][i] for j in n),zero)+(m-len(n))*vals[b][i])/m for i in range(2)]
        X=mv(self.UI,[self.g.f(self.axis,p,u,v) for p in self.p]+avg)
        V={j:tuple(p+q for p,q in zip(mv(self.DI,[a-b for a,b in zip(w,avg)]),X[-2:])) for j,w in vals.items()}
        return tuple(X[:12]),V,b
    @memo(None)
    def out(self,T,u,v):
        T,u,v=canonical(T,u,v);x=self.g.f(self.axis,T,u,v);_,p,q=canonical(('null',(),0),u,v);base,W,bulk=self.bridge(p,q)
        order=list(dict.fromkeys(i for i in (u[1],v[1]) if i>=6));Q={i:j for j,i in enumerate(order,6)}
        a=dot([self.kappa(T,z) for z in self.F],base)
        J=vs(*T[1],u[1],v[1]);extra=max(J,default=5)+1
        def f(j):
            v0=[self.kappa(T,(h,j)) for h in range(2)];return dot(v0,W[Q.get(j,bulk)])
        return x-a-sum(map(f,J),zero)-(m-len(J))*f(extra)

def cols(T,j,J):
    U=vs(*T[1]);q=max(U,default=5)+1;D0={(1,2),(1,3),(1,0),(0,2),(0,3),(0,0)};out=[]
    for i in (j,(j+1)%3):
        D0i=D0.copy() if i==0 else set()
        if i==J.axis:D0i.add(J.coord)
        out.append([(h,v) for h,v in product(range(2),(*fixed,*U,q)) if (h,v) not in D0i])
    a,b=out
    for u in a:
        for v in b+([(0,q+1),(1,q+1)] if u[1]==q else []):yield u,v

def run(axis):
    S=Prior(); suffix='-mixed' if axis else '';
    N=40;P=Counter(as_tuple(z) for z,x in json.loads((C/f'C-FMM-26-seventh-pivot-orbits-n{N}{suffix}.json').read_text())['tagged']);
    if any(k[0]=='fresh' for k in P):
        assert axis==1 and [k for k in P if k[0]=='fresh']==[('fresh',(1,),0)]
        S.fresh_b=fresh_B(S)
    J=Seventh(S,axis,P);dt=[str(factor(k.as_expr())) for k in [J.det0,J.det1]];print('seventh pivot blocks',axis,dt,flush=True)
    mm=Symbol('m');
    for q in [J.det0,J.det1]:
        for p in q.as_expr().as_numer_denom():assert not any(x.is_Integer and x>=5 for x in Poly(p,mm).ground_roots()),str(q)
    q=json.loads((C/'C-FMM-26-symbolic-six-k3.json').read_text());D={as_tuple(tag) for tag,j,m0 in q['deaths']};
    D.update(('boundary',(f'f{r}',),(k,)) for r in (0,2,3) for k in (14,16,15,23,0));D.update(('edge',('f1','f4'),(k,)) for k in (4,5,9,11))
    d=14;W=Counter(E_symbolic(r,d) for r in E_labels(d));n0=zero;death=[];direct=(axis+2)%3;
    for i,(tag,c) in enumerate(sorted(W.items()),1):
        if tag in D:continue
        T=decode(tag);a=len(vs(*T[1]));mult=one*c
        for k in range(a):mult*=(m-k)/(d-6-k)
        if not any(S.f(direct,T,u,v) for u,v in cols(T,direct,J)):
            death.append([tag,'direct',str(mult)]);continue
        Q={v for u,v in cols(T,axis,J)}
        if any(J.kappa(T,v) for v in sorted(Q)) and not any(J.out(T,u,v) for u,v in cols(T,axis,J)):
            death.append([tag,'gauge',str(mult)]);continue
        n0+=mult
        if i%100==0:print('seventh count',axis,i,len(W),str(n0),flush=True)
    bound=n0+12-sum(1 for t in P if t[0]=='fresh');report=dict(axis=axis,rank_bound=str(bound),deaths=death,delta0=dt[0],delta1=dt[1],pivots=[(x,c) for x,c in sorted(P.items())],table=[[d,str(eval_at(bound,d-6))] for d in range(11,26)])
    (C/f'C-FMM-27-symbolic-seventh{suffix}.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ('deaths','pivots')},flush=True)

if __name__=='__main__':run(int(sys.argv[1]))
