"""Seek and exactly certify the last two orbit relations over Q(m)."""
from collections import defaultdict, Counter
from functools import lru_cache as memo
from itertools import product
import json,sys
from math import prod
from time import perf_counter
from sympy import Rational, symbols, rational_interpolate
from flint import fmpq,fmpq_mat
import numpy as np
import five_cut_symbolic as z
from five_cut_symbolic import K,m,zero,one,co,coords,vs,collapse,decode,eval_at,init
HERE=z.HERE

M0=7


def as_tuple(x):return tuple(map(as_tuple,x)) if isinstance(x,list) else x


def nk(x):return K(int(x))


def fall(x,e):return prod(x-j for j in range(e))


def pop(v):return (1<<(v-6)) if v>=6 else 0


class State:
    def __init__(self):self.mods=[]
    def c(self,j,T,U,V):
        Q=co(5,j,T,U,V)
        for k,P,C in self.mods:
            if k!=j:continue
            H=C.get(T)
            if H:Q=Q-H*self.c_earlier(k,P,U,V,P)
        return Q
    def c_earlier(self,j,T,U,V,pivot):
        Q=co(5,j,T,U,V)
        for k,P,C in self.mods:
            if P==pivot:break
            if k==j and T in C:Q=Q-C[T]*self.c_earlier(j,P,U,V,P)
        return Q


def allcoords(j):return [(k,q) for k,q in product(range(2),range(6+M0)) if q>=6 or (k,q) in z.row_options(j,5)]


def orow(u,v,w,x):
    a=collapse((u[1],v[1],w[1],x[1]));return (u[0],a[0],v[0],a[1],w[0],a[2],x[0],a[3])


@memo(None)
def oc(I):return orow(*I)


def factor(S,j,T):
    out=[];q=zero.denom
    for u,v in product(allcoords(j),allcoords((j+1)%3)):
        f=S.c(j,T,u,v)
        if f:
            out.append((u,v,f,pop(u[1])|pop(v[1])));q=q.lcm(f.denom)
    return [(u,v,p.numer*q.exquo(p.denom),k) for u,v,p,k in out],q


def orbcol(S,j,T):
    U,dn=factor(S,(j+1)%3,T);V,dm=factor(S,(j+2)%3,T)
    d=dn*dm; rows={};tagmask=0
    for u in vs(*T[1]):tagmask|=pop(u)
    narr=len(vs(*T[1]));style=K(3 if narr==3 and T[0]=='triangle_cube' else 1);term=fall(m,narr)/style
    for u,v,f,k in U:
        for w,x,g,l in V:
            o=oc((u,v,w,x));q=((k|l)&~tagmask).bit_count(); key=(o,q);s=f*g
            if key in rows:rows[key]+=s
            else:rows[key]=s
    done=defaultdict(lambda:zero)
    for (o,q),p in rows.items():
        if p:
            val=term*fall(m-narr,q)*K((p,d))/(fall(m,len(vs(*o[1::2])))*fall(M0-narr,q))
            done[o]+=val
    return {k:v for k,v in done.items() if v}


def prop(S,j,p,T):
    if p==T:return one
    ratios=set()
    for u,v in coords(T,j,5):
        a=S.c(j,p,u,v);b=S.c(j,T,u,v)
        assert a or not b,(j,p,T,u,v,b)
        if a:ratios.add(b/a)
    assert len(ratios)==1,ratios
    return ratios.pop()


def raw_ratio(S,j,U,V):
    return prop(S,(j+1)%3,U,V)*prop(S,(j+2)%3,U,V)


def linear_system(S,j,tags,fixed):
    free=[t for t in tags if t not in fixed];N=len(free)
    rows=defaultdict(dict); dt=perf_counter()
    for i,T in enumerate(free):
        C=orbcol(S,j,T)
        for r,v in C.items():rows[r][i]=v
        if (i+1)%25==0:print('columns',i+1,len(rows),'secs',round(perf_counter()-dt,2),z.raw.cache_info(),flush=True)
    for t,h in fixed.items():
        for r,v in orbcol(S,j,t).items():
            d=rows[r];d[N]=d.get(N,zero)-v*h
    return rows,free


def independent(data,N):
    P=10000019
    def ev(c):
        v=eval_at(c,7);return int(v.numerator)*pow(int(v.denominator),-1,P)%P
    raw=sorted(data,key=lambda d:len(d));A=np.zeros((len(raw),N),dtype=np.int64)
    for i,rec in enumerate(raw):
        for j,c in rec.items():
            if j<N:A[i,j]=ev(c)
    order=np.arange(len(raw));k=0
    for j in range(N):
        nz=np.flatnonzero(A[k:,j]);assert len(nz),('singular section',j);u=k+int(nz[0]);A[[k,u]]=A[[u,k]];order[[k,u]]=order[[u,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,P)%P
        nz=np.flatnonzero(A[k+1:,j])+k+1
        A[nz,j:]=(A[nz,j:]-A[nz,j,None]*A[k,j:])%P
        k+=1
    return [raw[i] for i in order[:N]]


def evaluate(section,N,M):
    def ev(c):
        q=eval_at(c,M);return fmpq(int(q.numerator),int(q.denominator))
    A=[[fmpq(0)]*N for _ in range(N)];B=[fmpq(0)]*N
    for i,rec in enumerate(section):
        for j,c in rec.items():
            v=ev(c)
            if j==N:B[i]=v
            else:A[i][j]=v
    C=fmpq_mat(A).solve(fmpq_mat(N,1,B))
    return [Rational(int(C[j,0].numerator),int(C[j,0].denominator)) for j in range(N)]


def interpolate(data):
    x=symbols('m');n=len(data[0][1]);results=[]
    for i in range(n):
        pts=[(m0,r[i]) for m0,r in data]
        if len(set(y for x,y in pts))==1:results.append(K.from_expr(pts[0][1]));continue
        guess=None
        # All available points except the last two propose an interpolant.
        # The held-out two values are only a cheap filter; the full identity
        # will be checked symbolically below.
        for size in range(2,len(pts)-1):
            opts=list(range(size));opts.sort(key=lambda i:abs(2*i+1-size))
            for k in opts:
                f=rational_interpolate(pts[:size],k,x)
                if all(f.subs(x,p)==q for p,q in pts[size:]):
                    guess=K.from_expr(f);break
            if guess is not None:break
        if guess is None:return None
        results.append(guess)
    return results


def solve_relation(S,j,tags,fixed):
    rows,free=linear_system(S,j,tags,fixed);N=len(free);print('full matrix',len(rows),N,flush=True)
    section=independent(list(rows.values()),N);data=[]
    for M in range(7,25):
        try:u=evaluate(section,N,M)
        except ZeroDivisionError:continue
        data.append((M,u));print('sampled',M,'digits',max(len(str(v)) for v in u),flush=True)
        if len(data)<7:continue
        ans=interpolate(data)
        if ans is None:continue
        C=ans+[one]
        for l in rows.values():
            res=sum((a*C[k]*(-1 if k==N else 1) for k,a in l.items()),zero)
            if res:break
        else:
            print('symbolic complete, all rows exact',len(rows),'functional samples',len(data),flush=True)
            return fixed|dict(zip(free,ans))
    raise ArithmeticError('No verified rational interpolation')


def serialize(C):return [[list(k),str(v)] for k,v in C.items()]


def run(steps,resume=False):
    from sympy import sympify
    init(5);S=State();data=json.load(open(HERE/'five-cut-relations-m9.json'))['relations'];out=[]
    for s,record in enumerate(data[:steps]):
        j=record['factor'];P=decode(as_tuple(record['pivot_symbol']));tags=[decode(as_tuple(k)) for k,_,_ in record['support']]
        fixed={decode(as_tuple(t)):prop(S,j,P,decode(as_tuple(t))) for t in record['drop_symbols']}
        if s==0 and resume:
            h=json.load(open(HERE/'five-cut-symbolic-relations.json'))[0];assert as_tuple(h['pivot'])==P
            ans={as_tuple(k):K.from_expr(sympify(v)) for k,v in h['relation']}
            assert all(ans[t]==c for t,c in fixed.items())
            print('reused exact first-stage certificate',len(ans),flush=True)
        else:ans=solve_relation(S,j,tags,fixed)
        out.append(dict(stage=s,pivot=P,factor=j,relation=serialize(ans)))
        S.mods.append((j,P,ans))
        (HERE/'five-cut-symbolic-relations.json').write_text(json.dumps(out,indent=2))
        if s==0:
            merge=[(('triangle_cube',(0,1,2),3),('triangle_cube',(0,1,3),3)),
                   (('triangle',(1,2,0),3),('triangle',(1,3,0),3))]
            for p,k in merge:
                q=raw_ratio(S,1,p,k);assert q
                print('symbolic merge coeff',p,k,q,flush=True)
                S.mods.append((1,p,{k:-one/q}));out.append(dict(merge=[p,k],coeff=str(-one/q)))
            (HERE/'five-cut-symbolic-relations.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 2,'--resume' in sys.argv)
