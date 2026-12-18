"""Proof over Q(m), m=d−6, for the simultaneous six-cut gauge via symmetry."""
from collections import Counter,defaultdict
from functools import lru_cache as memo
from itertools import product
import sys,json,math
from pathlib import Path
from sympy import symbols,Poly,QQ, factor
C=Path(__file__).resolve().parent;sys.path.insert(0,str(C.parent/'astra-E'))
import five_cut_symbolic as z
from five_cut_symbolic import K,m,zero,one,fixed,decode,co,vs,mv,dot,canonical,eval_at
from five_cut_transport import labels as E_labels,symbolic as E_symbolic
from C22_sparse_all_n import first_pivots
from C22_six_cut_parametric import gauge_pivots,labels

def inverse_det(A):
    n=len(A);assert all(len(Q)==n for Q in A);prod=one
    M=[list(r)+[one if i==j else zero for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n) if M[j][i]);
        if k!=i:M[k],M[i]=M[i],M[k];prod=-prod
        u=M[i][i];prod*=u;M[i]=[q/u for q in M[i]]
        for j in range(n):
            if j==i:continue
            v=M[j][i]
            if v:M[j]=[q-v*r for q,r in zip(M[j],M[i])]
    Q=[D[n:] for D in M];assert all(dot(r,c)==int(i==j) for i,r in enumerate(A) for j,c in enumerate(zip(*Q)));return Q,prod

def basis_pivots(d,ext):
    n=2*d;A=labels(d);L,R=first_pivots(n);F,G=gauge_pivots(d);G[2]=A['T',0,2,d,9];F[3]=A['T',0,1,3,4];L+=G;R+=F
    if ext>=1:R[3*n-1]=A['T',0,2,d,2]
    if ext>=2:R[n-1]=A['T',0,2,d,4]
    if ext>=3:R[2*n+6]=A['T',0,1,2,3]
    return L,R

class Joint:
    def __init__(self,l,axis):
        self.axis=axis;F=self.F=[(h,i) for a,r in ([(1,2),(1,3),(1,0)] if axis==0 else [(0,2),(0,3),(0,0)]) for h in range(2) for i in fixed for k in [0] if True]
        # actual coefficient coordinate: (deleted side-tag, free-other-tag)
        self.mask=([(1,2),(1,3),(1,0)] if axis==0 else [(0,2),(0,3),(0,0)])
        F=self.F=[(r,(a,i)) for r in self.mask for a in range(2) for i in fixed]
        B=self.B=[(r,(a,6)) for r in self.mask for a in range(2)]
        G=Counter(l);self.p=sorted(decode(k) for k,v in G.items() if not any(t.startswith('v') for t in k[1]));self.a=sorted(k for k,v in G.items() if any(t.startswith('v') for t in k[1]));
        assert len(self.p)==len(F)==36,(len(self.p),len(F));assert len(self.a)==len(B)==6,(len(self.a),len(B));
        assert all(G[k]==1 for k in G if k not in self.a)
        assert len({G[k] for k in self.a})==1
        v0=[decode(q,6) for q in self.a];v1=[decode(q,7) for q in self.a]
        A=[[self.kappa(p,q) for q in F] for p in self.p]
        T=[[self.kappa(p,q) for q in B] for p in self.p]
        D=[[self.kappa(p,q) for q in F] for p in v0]
        E=[[self.kappa(p,q) for q in B] for p in v0]
        N=[[self.kappa(p,q) for q in B] for p in v1]
        self.M0=[[*x,*(m*y for y in zz)] for x,zz in zip(A,T)]+[[*x,*(y+(m-1)*w for y,w in zip(r,s))] for x,r,s in zip(D,E,N)]
        self.M1=[[a-b for a,b in zip(x,y)] for x,y in zip(E,N)]
        self.UI,self.det0=inverse_det(self.M0);self.DI,self.det1=inverse_det(self.M1)

    @memo(None)
    def kappa(self,p,q):
        u,v=q
        if self.axis==2:u,v=v,u
        return co(0,self.axis,p,u,v)

    @memo(None)
    def bridge(self,u,v):
        n=tuple(vs(u[1],v[1]));b=max(n,default=5)+1
        vals={j:tuple(co(0,self.axis,decode(q,j),u,v) for q in self.a) for j in (*n,b)}
        avg=[(sum((vals[j][i] for j in n),zero)+(m-len(n))*vals[b][i])/m for i in range(6)]
        X=mv(self.UI,[co(0,self.axis,p,u,v) for p in self.p]+avg)
        V={j:tuple(p+q for p,q in zip(mv(self.DI,[a-b for a,b in zip(w,avg)]),X[-6:])) for j,w in vals.items()}
        return tuple(X[:36]),V,b

    @memo(None)
    def linear(self,tag,u,v):
        x=co(0,self.axis,tag,u,v)
        _,c,d=canonical(('null',(),0),u,v);base,W,bulk=self.bridge(c,d)
        order=list(dict.fromkeys(i for i in (u[1],v[1]) if i>=6));Q={i:j for j,i in enumerate(order,6)}
        a=dot([self.kappa(tag,q) for q in self.F],base)
        J=vs(*tag[1],u[1],v[1]);extra=max(J,default=5)+1
        def f(j):
            uu=[self.kappa(tag,(r,(h,j))) for r in self.mask for h in range(2)];return dot(uu,W[Q.get(j,bulk)])
        return x-a-sum(map(f,J),zero)-(m-len(J))*f(extra)

def coords(tag,a):
    removed={(1,2),(1,3),(1,0),(0,2),(0,3),(0,0)};survivors=[(h,i) for h in range(2) for i in fixed if (h,i) not in removed];full=[(h,i) for h in range(2) for i in fixed];F,G=[survivors,full] if a==0 else [full,survivors]
    U=vs(*tag[1]);k=max(U,default=5)+1;X=F+[(j,i) for j in range(2) for i in (*U,k)]
    for u in X:
        Y=G+[(j,i) for j in range(2) for i in (*U,k)]+([(0,k+1),(1,k+1)] if u[1]==k else [])
        for v in Y:yield u,v

def run(ext):
    d=14;L,R=basis_pivots(d,ext);Z=E_labels(d);g=[]
    for ax,P in [(0,L),(2,R)]:
        p=[E_symbolic(Z[i],d) for i in P];J=Joint(p,ax);g.append(J);print('symbolic pivot blocks',ax, str(J.det0),str(J.det1),flush=True)
    raw=Counter(E_symbolic(r,d) for r in Z);rank=zero;death=[];stats=Counter();W={};
    for i,(tag,n) in enumerate(sorted(raw.items()),1):
        q=decode(tag);u=len(vs(*q[1]));assert all(t in q[1] for t in range(6,6+u));mult=one*n
        for k in range(u):mult*= (m-k)/(d-6-k)
        for ax,J in zip((0,2),g):
            if not any(J.linear(q,u,v) for u,v in coords(q,ax)):
                death.append([tag,ax,str(mult)]);stats[(tag[0],ax)]+=1;break
        else:rank+=mult;W[q]=str(mult)
        if i%150==0:print('orbit progression',i,len(raw),'rank-so-far',str(rank),flush=True)
    report=dict(joint=ext,raw_rank_in_Qm=str(rank),raw_orbits=len(raw),deaths=death,delta0=[str(j.det0) for j in g],delta1=[str(j.det1) for j in g],ranks=[[d0,str(eval_at(rank,d0-6))] for d0 in range(11,25)])
    (C/f'C-FMM-26-symbolic-six-k{ext}.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k!='deaths'},flush=True)

if __name__=='__main__':run(int(sys.argv[1]))
