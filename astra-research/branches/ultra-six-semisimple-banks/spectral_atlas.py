#!/usr/bin/env python3
"""Maximal ghost stabilizers with semisimple support allocation, exact square replay."""
from semisimple import *
from multicorner_v2 import scouted,fit
from itertools import product
import time
OUT=Path(__file__).resolve().parent


def load(f):
    if f.suffix!='.fmm':return import_seed(f)
    with f.open()as stream:
        h,a,b,c,r=next(stream).split();assert h=='FMMQ1';d=tuple(map(int,(a,b,c)));T=[]
        for l in stream:
            if not l.strip():continue
            v=iter(map(int,l.split()));w=Q(next(v),next(v));S=[]
            for k in range(3):S.append({next(v):Q(next(v))for i in range(next(v))})
            assert next(v,None)is None;T.append((w,*S))
        assert len(T)==int(r)
    return d,T


def totalpoly(P):
    U=(Q(1),)
    for p in P:U=polyproduct(U,(*tuple(map(Q,p)),Q(1)))
    return U[:-1]


def full_palette(T,p,n):
    g=len(p);P=powers(T,g,n);S=tuple(transpose(u)for u in P);E=[];F=[];H=[]
    for j in range(n):E.append(tuple(P[k][j][i]for i in range(n)for k in range(g)))
    for l,i in product(range(1,g),range(n)):
        F.append(tuple(-S[l][i][j]if k==0 else Q(j==i and k==l)for j in range(n)for k in range(g)))
    L=tuple(null(list(zip(*(flatten(Q0)for Q0 in P))),g));h=g-len(L)
    J=tuple(tuple(Q(i==j+1)if j+1<g else -p[i]for j in range(g))for i in range(g));Q0=tuple(eye(g))
    for k in range(h):H.append(flatten(Q0));Q0=tuple(lin(J,r)for r in Q0)
    for v,j in product(L,range(g)):H.append(tuple(v[i]if k==j else Q(0)for i,k in product(range(g),repeat=2)))
    assert len(H)==h+g*(g-h) and ind(H)==len(H)
    for e0 in E:
        for h0 in H:
            y=tuple(sum(e0[g*i+k]*h0[g*k]for k in range(g))for i in range(n));R=tuple(tx(u,y)for u in P)
            assert all(sum(e0[g*i+k]*h0[g*k+l]for k in range(g))==R[l][i]for i,l in product(range(n),range(g)))
    Z0=null([z[i*g:(i+1)*g]for z in F for i in range(n)],g)
    B=[tuple(x)+(Q(0),)*(2*n*g)for x in H]
    for v,i in product(L,range(n)):B.append((Q(0),)*(g*g)+tuple(v[k]if j==i else Q(0)for k in range(g)for j in range(n))+(Q(0),)*(n*g))
    for v,i in product(Z0,range(n)):B.append((Q(0),)*(g*g+n*g)+tuple(v[k]if j==i else Q(0)for j in range(n)for k in range(g)))
    return (tuple(E),tuple(B),tuple(F)),dict(active_degree=h,corner_dim=len(H),left_band=len(L)*n,right_band=len(Z0)*n)


def data(d,n,g,T,K):
    n0,n1,n2=d;assert d==(n,n+g,n+g);R=tuple(tuple(i for i in range(d[h])if i not in K[h])for h in range(3));C=[]
    B=tuple(i*n2+j for i in R[1]for j in R[2])+tuple(i*n2+j for i in R[1]for j in K[2])+tuple(i*n2+j for i in K[1]for j in R[2])
    linear=[tuple(i*n1+j for i in K[0]for j in R[1]),B,tuple(i*n0+j for j in K[0]for i in R[2])]
    for h in range(3):
        c=(h+1)%3;I=tuple(i*d[c]+j for i in K[h]for j in K[c]);J=linear[h]
        C.append([(tuple(t[h+1].get(i,Q(0))for i in J),tuple(-t[h+1].get(i,Q(0))for i in I))for t in T])
    return C


def profiles(P,n):
    W=[]
    def go(i,m,s):
        if i==len(P):
            if not m:W.append(s)
        else:
            k=len(P[i]);
            for j in range(m//k+1):go(i+1,m-j*k,(*s,j))
    go(0,n,());return W


def permute(T,rng):
    n=len(T);L=list(range(n));rng.shuffle(L);return tuple(tuple(T[i][j]for j in L)for i in L)


def skinny(T,rng):
    n=len(T);H=eye(n)
    for k in range(rng.randrange(1,4)):
        i,j=rng.sample(range(n),2);H[i]=add(H[i],scale(H[j],rng.choice((-1,1))))
    J=tuple(solve_columns(H,x)for x in eye(n));return tuple(lin(H,lin(T,x))for x in J)


def permanent(X,n,g):
    D=[defaultdict(int),defaultdict(int)]
    for k,h in enumerate((0,2)):
        for u,w in X[h]:
            if any(w)or not any(u):continue
            j=next(x for x in u if x)
            b=tuple(scale(u[a::g],1/j)for a in range(g));D[k][b]+=1
    return tuple(sorted(S,key=lambda y:(-S[y],y))for S in D)


def assemble(M,P,n,profile,rng):
    F=M['forced'];r=tuple(x-y for x,y in zip(profile,F))
    if any(v<0 for v in r)or sum(v*len(x)for v,x in zip(r,P))!=M['m']:return None
    for k in range(8):
        T=rows_to_T(M,random_blocks(M,r,rng))
        if T is not None:return T
    return None


def make(X,n,P,v,seed):
    rng=random.Random(seed);d=sum(map(len,P));p=totalpoly(P);M=profiles(P,n);A,C=permanent(X,n,d);J=[];R=[];Tdone=set();trials=0
    def add(T,m,kind):
        if T is None or T in Tdone:return
        Tdone.add(T);G,R0=full_palette(T,p,n);G0=dict(profile=m,kind=kind,nonphysical=any(k and len(h)>1 for h,k in zip(P,m)),**R0)
        R.append((G,G0,T))
    # Diversity of active irreducible profiles, including those with unused
    # factors whose exact corner stabilizer is much larger than K[J].
    M.sort(key=lambda m:(sum(len(h)for h,k in zip(P,m)if k),-sum(len(h)*k for h,k in zip(P,m)if len(h)>1),m))
    for m in M[:max(5,v.layouts//4)]:
        T=pqbasis(P,m,n);add(T,m,'profile');add(permute(T,rng),m,'permuted');add(skinny(T,rng),m,'one- to three-row conjugate')
    for w in range(v.field_trials):
        U=[];Y=[];T0=None;m0=None
        Z=[(h,L)for h,S in enumerate((A,C))for L in rng.sample(S,min(len(S),4))]
        rng.shuffle(Z)
        for h,L in Z:
            U0=U if h else [*U,L];Y0=[*Y,L]if h else Y
            D,err=prepare(P,n,U0,Y0);trials+=1
            if D is None:continue
            P1=list(M);rng.shuffle(P1)
            for m in P1[:min(12,len(P1))]:
                T=assemble(D,P,n,m,rng)
                if T is not None:break
            else:continue
            T0=T;m0=m;U=U0;Y=Y0
        if T0 is not None:add(T0,m0,['relations',len(U),len(Y)])
    # Keep a share from physical controls, partially nonphysical graphs and more active factors.
    R.sort(key=lambda x:(not x[1]['nonphysical'],x[1]['active_degree'],str(x[1]['kind']),x[1]['profile']))
    if len(R)>v.layouts:
        H=R[:v.layouts-v.layouts//4];H.extend(rng.sample(R[len(H):],v.layouts-len(H)));R=H
    return R,trials


def cut_options(d,T,n,g,v):
    if d==(n,n+g,n+g):return [(d,T,())]
    H=possible_cores(d,T,n,[set()for _ in range(3)],min(v.charts*25,130),v.parent_samples,random.Random(v.seed));S=[];seen=set()
    for b,K in H:
        J=tuple(sorted(set(range(d[0]))-set(K[0]),reverse=True));
        if J in seen:continue
        seen.add(J);q,U=d,T
        for i in J:q,U=shorten(q,U,0,i)
        assert q==(n,n+g,n+g)
        S.append((q,U,J))
        if len(S)>=v.pcuts:break
    return S


def bins(g):
    if g==2:return ((0,),(-1,)),((-2,0),)
    if g==3:return ((0,),(-2,0)),((0,),(-1,),(1,))
    if g==4:return ((0,),(-1,),(-2,0)),((1,0),(-2,0))
    raise ValueError(g)


def audit(V,n):
    e.verify((n,)*3,V);return 'Z'if all(w.denominator==1 and all(v.denominator==1 for A in U for v in A.values())for w,*U in V)else'Q'


def run(n,g,f,o):
    d0,T0=load(f);e.verify(d0,T0);seen=set();best={'any':len(T0),'nonphysical':len(T0)};literal=len(T0)
    print(json.dumps(dict(source=f.name,parent=d0,parent_rank=len(T0),n=n,g=g)),flush=True)
    for d,T,outer in cut_options(d0,T0,n,g,o):
        I=possible_cores(d,T,n,[set()for _ in range(3)],o.charts,o.parent_samples,random.Random(o.seed));literal=min(literal,I[0][0])
        for chart,(raw,K)in enumerate(I):
            X=data(d,n,g,T,K);V=[];sumtrials=0;plans=[]
            for i,P in enumerate(bins(g)):
                R,trials=make(X,n,P,o,o.seed+i+chart);sumtrials+=trials
                for B,H,T0 in R:V.append((B,H,T0,P))
            A=[x[0]for x in V];mod=next(p for p in (101,127,257,509,1009,971,977)if all(x.denominator%p for H in A for F in H for u in F for x in u)and all(z.denominator%p for Z in X for a,b in Z for z in (*a,*b)))
            o.layouts0=o.layouts;o.layouts=len(A);D,O,plan,P=scouted(n,T,[(raw,K,X)],A,mod,o);o.layouts=o.layouts0
            print(json.dumps(dict(source=f.name,shorten=outer,chart=chart,literal=raw,plans=len(P),field_trials=sumtrials,palettes=len(A),top=plan[:6])),flush=True)
            # Keep two queues so a very efficient coordinate control does not suppress all graph trials.
            pools=[[],[]]
            for q,t,G in P:
                _,j=O[t];tag=bool(V[j][1]['nonphysical'])
                if len(pools[tag])<o.replays:pools[tag].append((q,j,G))
                if all(len(x)>=o.replays for x in pools):break
            for u,j,G in [*pools[0],*pools[1]]:
                Y=fit(X,A[j],n,G)
                if Y is None:continue
                W,F=Y;U=glue(T,W,F);sig=frozenset((w,tuple(tuple(sorted(x.items()))for x in U))for w,*U in U)
                if sig in seen:continue
                seen.add(sig);R,log=e.reduction(U,(n,)*3)if n<=5 else(U,None)
                z=len(R);state=V[j][1];tag=state['nonphysical']
                if z>=best['any']and (not tag or z>=best['nonphysical']):continue
                best['any']=min(best['any'],z)
                if tag:best['nonphysical']=min(best['nonphysical'],z)
                ring=audit(R,n);p0=OUT/f'{n}x{n}x{n}_r{z}_{ring}_spectral-{int(tag)}-{f.name.split(".")[0]}.fmm.gz'
                if o.export and not p0.exists():writes(p0,(n,)*3,R)
                print(json.dumps(dict(source=f.name,n=n,shorten=outer,chart=chart,rank=z,raw=len(U),literal=raw,ring=ring,witness=p0.name,brent=n**6,core=K,labels=G,factors=V[j][3],T=[[str(x)for x in row]for row in V[j][2]],**state)),flush=True)
                if n==4 and (z<=47 or z==48 and ring=='Z')or n==5 and z<93 or n==6 and z<153 or n==8 and (z<336 or z<343 and ring=='Z'):return
    print(json.dumps(dict(source=f.name,n=n,g=g,best=best,best_literal=literal,distinct=len(seen))),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('spec',nargs='+');a.add_argument('--seed',type=int,default=7600);a.add_argument('--pcuts',type=int,default=2);a.add_argument('--charts',type=int,default=3)
    a.add_argument('--parent-samples',type=int,default=68000);a.add_argument('--layouts',type=int,default=22);a.add_argument('--field-trials',type=int,default=5)
    a.add_argument('--replays',type=int,default=4);a.add_argument('--steps',type=int,default=60);a.add_argument('--sketch',type=int,default=16);a.add_argument('--export',action='store_true');o=a.parse_args()
    for s in o.spec:
        n,g,f=s.split('::');run(int(n),int(g),Path(f),o)
