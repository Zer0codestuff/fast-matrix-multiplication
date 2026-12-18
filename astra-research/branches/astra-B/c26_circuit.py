"""Executable sub-seven C26 circuit, exact Fraction arithmetic, branch-local."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import gzip,hashlib,json,random,sys
from itertools import product
from e12_circuit import Tape,Source,N,canonical,decode,gauge,field,expr,tags,weighted_adjoint

C=Path('../astra-C')
def add_seventh(A,z,plan,d):
    m=d-6;U=list(range(6,d));D=plan['plan']
    def a(u,v):return A.get((u,v),z)
    def mv(q,i):return (q[0],i) if q[1]==6 else q
    @cache
    def val(k,x,y,i=-1):
        if k=='ff':return a(x,y)
        if k=='fo':return sum(a(x,(y,j)) for j in U)
        if k=='of':return sum(a((x,j),y) for j in U)
        if k=='diag':return sum(a((x,j),(y,j)) for j in U)
        if k=='off':return sum(a((x,j),(y,t)) for j in U for t in U if j!=t)
        if k=='input':return a(mv(x,i),mv(y,i))
        if k=='diag_local':return a((x,i),(y,i))
        if k=='row':return sum(a((x,i),(y,j)) for j in U if i!=j)
        if k=='col':return sum(a((x,j),(y,i)) for j in U if i!=j)
        raise ValueError(k)
    def prep(D):
        return [(k[0],tuple(k[1]) if isinstance(k[1],list) else k[1],
                    tuple(k[2]) if len(k)>2 and isinstance(k[2],list) else k[2] if len(k)>2 else None,
                    field((p,q),m)) for k,p,q in D]
    G=[sum(val(k,x,y)*v for k,x,y,v in prep(L)) for L in D['global_rows']]
    V={tuple(q):v for q,v in zip(D['fixed'],G)}
    for t,J in enumerate(D['local_rows']):
        P=prep(J)
        for i in U:
            V[t,i]=sum((G[-2+t] if k=='base' else val(k,x,y,i))*q for k,x,y,q in P)
    c=tuple(plan['coordinate'])
    A.update({(c,v):k for v,k in V.items()})


def affine(T,d,R0,plan=None,extra=None):
    R=R0;ax=plan['role'] if plan else 1;m=d-6
    U=list(range(6,d));A={};Z=T.zero
    for i,j in product(R[ax],R[(ax+1)%3]):A[i,j]=T.atom(len(A))
    if extra:add_seventh(A,Z,extra,d)
    if plan:
        def a(u,v):return A.get((u,v),Z)
        def fix(u,i):return (u[0],i) if u[1]==6 else u
        @cache
        def value(t,x,y,i=-1):
            if t=='ff':return a(x,y)
            if t=='fo':return sum(a(x,(y,j)) for j in U)
            if t=='of':return sum(a((x,j),y) for j in U)
            if t=='diag':return sum(a((x,j),(y,j)) for j in U)
            if t=='off':return sum(a((x,j),(y,k)) for j in U for k in U if j!=k)
            if t=='x':return a(fix(x,i),fix(y,i))
            if t=='local_diag':return a((x,i),(y,i))
            if t=='row':return sum(a((x,i),(y,j)) for j in U if i!=j)
            if t=='col':return sum(a((x,j),(y,i)) for j in U if i!=j)
            raise ValueError(t)
        def prep(D):
            return [(k[0],tuple(k[1]) if isinstance(k[1],list) else k[1],
                        tuple(k[2]) if len(k)>2 and isinstance(k[2],list) else k[2] if len(k)>2 else None,
                        field((p,q),m)) for k,p,q in D]
        G=[sum(value(k,x,y)*v for k,x,y,v in prep(D)) for D in plan['global_rows']]
        # Complete every target only after all aggregate signals have been evaluated.
        V={tuple(map(tuple,q)):k for q,k in zip(plan['fixed_outputs'],G)}
        for w,(q,row) in enumerate(zip(plan['ordinary_outputs'],plan['local_rows'])):
            u0,(a0,h)=map(tuple,q);assert h==6
            zz=prep(row)
            for i in U:
                V[u0,(a0,i)]=sum((G[36+x] if k=='base' else value(k,x,y,i))*v for k,x,y,v in zz)
        for (u,v),w in V.items():A[(u,v) if ax==0 else (v,u)]=w
    order=[(a,i if i<5 else 5 if i==d-1 else i+1) for a,i in product(range(2),range(d))]
    return [[A.get((u,v),Z) for v in order] for u in order]

def partial_rows(c,out):
    need=set(map(abs,out))
    for j in range(len(c.code)-1,c.n,-1):
        if j in need:
            op,a,b=c.code[j];need.add(abs(a))
            if op=='A':need.add(abs(b))
    D={i:{i-1:F(1)} for i in need if 0<i<=c.n}
    for i in sorted(need):
        if i<=c.n:continue
        op,a,b=c.code[i];terms=[(a,F(1)),(b,F(1))] if op=='A' else [(a,F(b))];v=defaultdict(F)
        for x,q in terms:
            for j,u in D[abs(x)].items():v[j]+=u*(q if x>0 else -q)
        D[i]={j:u for j,u in v.items() if u}
    return [{j:q*(1 if i>0 else -1) for j,q in D[abs(i)].items()} for i in out]

def chart(signals):
    F0=partial_rows(signals[0].C,[q.x for q in signals]);V=[];B=[];K=[];P=[]
    for index,p in enumerate(F0):
        v=p.copy();row={};rec=[F(i==index) for i in range(len(F0))]
        for i,k in enumerate(P):
            x=v.get(k,F(0))
            if not x:continue
            row[i]=x;rec=[a-x*b for a,b in zip(rec,B[i],strict=True)]
            for j,q in V[i].items():
                a=v.get(j,F(0))-x*q
                if a:v[j]=a
                else:v.pop(j,None)
        if v:
            k=min(v);x=v[k];P.append(k);V.append({p:q/x for p,q in v.items()});row[len(B)]=x;B.append([q/x for q in rec])
        K.append(row)
    return B,[[r.get(k,F(0)) for k in range(len(B))] for r in K]

def rref(A):
    A=[list(map(F,r)) for r in A];n=len(A);m=len(A[0]);P=[]
    for j in range(m):
        k=next((i for i in range(len(P),n) if A[i][j]),None)
        if k is None:continue
        i=len(P);A[i],A[k]=A[k],A[i];v=A[i][j];A[i]=[x/v for x in A[i]]
        for k,r in enumerate(A):
            q=r[j]
            if k!=i and q:A[k]=[x-q*y for x,y in zip(r,A[i],strict=True)]
        P.append(j)
        if len(P)==n:break
    return A,P
def inv(A):
    n=len(A);B,P=rref([list(r)+[F(i==j) for j in range(n)] for i,r in enumerate(A)])
    if P!=list(range(n)):return None
    return [r[n:] for r in B]
def null(A):
    B,P=rref(A);Q=[]
    for j in range(len(B[0])):
        if j in P:continue
        v=[F(0)]*len(B[0]);v[j]=F(1)
        for i,k in enumerate(P):v[k]=-B[i][j]
        Q.append(v)
    return Q
def mm(A,B):return [[sum(x*y for x,y in zip(r,s,strict=True)) for s in zip(*B)] for r in A]

def pencil_recipes(S):
    (A,a),(B,b),(D,c)=map(chart,S)
    assert (len(A),len(B),len(D))==(4,4,2)
    M,N=[[[sum(c[t][k]*a[t][i]*b[t][j] for t in range(5)) for j in range(4)] for i in range(4)] for k in range(2)]
    for alpha in range(5):
        R=[[u+alpha*v for u,v in zip(s,t)] for s,t in zip(M,N)]
        T=inv(R)
        if T is not None:break
    assert T is not None
    X=mm(T,N);w=[];U=[]
    for u in (F(0),F(1,2),F(1)):
        V=null([[q-u*int(i==j) for j,q in enumerate(row)] for i,row in enumerate(X)])
        U.extend(V);w.extend([u]*len(V))
    assert len(U)==4;G=list(zip(*U));GI=inv(G);assert GI is not None
    Z=mm(R,G)
    assert mm(mm(Z,[[w[i] if i==j else F(0) for j in range(4)] for i in range(4)]),GI)==N
    assert mm(mm(Z,[[1-alpha*w[i] if i==j else F(0) for j in range(4)] for i in range(4)]),GI)==M
    def comb(coef,vecs):return [sum(a*b for a,b in zip(coef,r,strict=True)) for r in zip(*vecs)]
    return [(comb(col,A),comb(row,B),[(1-alpha*h)*a+h*b for a,b in zip(D[0],D[1],strict=True)],h)
            for col,row,h in zip(zip(*Z),GI,w,strict=True)]

def pencil(S,recipes=None):
    if recipes is None:recipes=pencil_recipes(S)
    for a,b,c,h in recipes:
        vals=[sum(q*u for q,u in zip(r,s,strict=True)) for r,s in zip((a,b,c),S,strict=True)]
        yield vals,h


def integral_pencil(S,skip_zero=False):
    """Common exact C33 5-to-4 patch in original local factors."""
    A,B,C=S;P=A[3]+A[2]
    first=None
    if not skip_zero:first=(A[0]+A[1],B[0]+B[4],C[0])
    else:
        z=B[0]+B[4]
        if isinstance(z,N) and z.x:assert not partial_rows(z.C,[z.x])[0]
    return [t for t in (first,(A[2],B[2]-B[3],C[2]),(P,B[4]+B[3],C[2]),(P+A[4],B[4],C[4])) if t]


def compile(d,variant="c26",integral=False):
    m=d-6;a=2*d-6;n=2*d;D=json.loads(Path('C26-AFFINE-FILL-PLANS.json').read_text())
    plan={q['role']:q for q in D}
    order=[(k,i if i<5 else 5 if i==d-1 else i+1) for k,i in product(range(2),range(d))]
    Rb=[[q for q in order if p or q[1] not in (0,2,3)] for p in range(3)]
    p7=0 if variant=='homogeneous' else 1 if variant=='mixed' else None
    d7=None;R=[t.copy() for t in Rb]
    if p7 is not None:
        d7=json.loads(Path('C27-SEVENTH-FILL-PLANS.json').read_text())[p7]
        coord=tuple(d7['coordinate']);R[p7].remove(coord)
        assert tuple(Rb[p7])!=tuple(R[p7])
    A=list(map(len,R));T=[Tape(A[p]*A[(p+1)%3]) for p in range(3)]
    Y=[Source(affine(T[p],d,R,plan.get(p),d7 if p==p7 else None)) for p in range(3)]
    if p7 is not None and not integral:
        B=list(map(len,Rb));T0=[Tape(B[p]*B[(p+1)%3]) for p in range(3)]
        Y0=[Source(affine(T0[p],d,Rb,plan.get(p))) for p in range(3)]
    for y in Y:y.steiner=True
    D=json.loads(Path('C26-UPDATE-ORBITS.json').read_text());K=json.loads(Path('C26-SHIFT-TABLE-BUDGET.json').read_text())
    Cc={p:{(k,tuple(v),b):expr(q,m) for k,v,b,q in v} for p,v in zip((0,2),D['maps'])}
    cover={q['phase']:{(u,v,col,expr(c,m)) for u,v,col,c in q['cover']} for q in K['degree2']}
    piv={0:('edge',(1,4),4),2:('edge',(1,4),5)}
    for p,t in piv.items():Y[p].install(p,Y[p].form(t,p),Cc[p],cover[p],bulk_both=True)
    killed={decode(t,d) for t,_,_ in json.loads((C/'C-FMM-26-symbolic-six-k3.json').read_text())['deaths']}
    killed.update(('edge',(1,4),i) for i in (4,5,9,11))
    if p7 is not None:
        suffix='-mixed' if p7==1 else ''
        killed.update(decode(t,d) for t,_,_ in json.loads((C/f'C-FMM-27-symbolic-seventh{suffix}.json').read_text())['deaths'])
    bd=[[(('boundary',(i,),k)) for k in (14,16,15,23,0)] for i in (0,2,3)]
    temp={t for P in bd for t in P};assert not temp&killed
    out=[[],[],[]];W=[];syn=[]
    def append(a,b,c,w,s=False):
        for p,q in enumerate((a,b,c)):
            assert isinstance(q,N) and q.x;out[p].append(q.x)
        W.append(w);syn.append(s)
    for t in tags(d):
        key=canonical(t,d)
        if key in killed or t in temp:continue
        stores=[]
        for p in range(3):
            y=Y[p];v=y.form(t,p)
            if p in Cc and sum(map(y.ord,t[1]))<2:
                q=Cc[p].get(key,F(0))
                if q:v=v-q*y.P
            stores.append(v)
        append(*stores,gauge(t,d,0),t[0] in ('triangle','triangle_cube') and d in t[1])
    for P in bd:
        F0=[[Y[p].form(t,p)*gauge(t,d,p) for t in P] for p in range(3)]
        if integral:
            for t in integral_pencil(F0,p7==1 and P[0][1]==(2,)):append(*t,F(1))
            continue
        recipes=pencil_recipes([[Y0[p].form(t,p)*gauge(t,d,p) for t in P] for p in range(3)]) if p7 is not None else None
        for t,h in pencil(F0,recipes):
            if p7==1 and P[0][1]==(2,) and h==0:
                if isinstance(t[1],N) and t[1].x:assert not partial_rows(T[1],[t[1].x])[0]
                continue
            append(*t,F(1))
    r=(8*d**3+36*d*d-110*d-120)//3
    if p7==0:r-=6*d+22
    if p7==1:r-=9*d-27
    assert r==len(W),(r,len(W));return A,T,out,W,syn,Y[2].frontier

def verify(d,variant="c26",integral=False):
    s,T,out,W,syn,front=compile(d,variant,integral);A,b,c=s;r=len(W);C=[t.live(u) for t,u in zip(T,out)]
    X,oo,stop=weighted_adjoint(T[2],out[2],W,syn,front,F(d-2));_,xc=X.live(oo)
    linear=sum(sum(y.values()) for _,y in C[:2])+sum(xc.values());bound=7*r-d**3+42*d*d+794*d-306
    if variant=='homogeneous':bound+=51*d+260
    if variant=='mixed':bound+=63*d+5
    if integral:bound-=320 if variant=='mixed' else 318
    assert linear<=bound,(linear,bound)
    D=dict(d=d,variant=variant,integral_pencil=integral,shape=s,products=r,linear=linear,linear_bound=bound,output=dict(xc),synthetic_stop=dict(stop))
    print(D,flush=True)
    g=random.Random(63126+d)
    for it in range(3):
        v=[[F(g.randint(-3,4),g.randint(1,5)) for _ in range(t.n)] for t in T[:2]]
        L,R=[t.evaluate(y,o) for t,y,o in zip(T,v,out)]
        got=X.evaluate([a*b for a,b in zip(L,R,strict=True)],oo)
        ref=[sum(v[0][i*b+j]*v[1][j*c+k] for j in range(b)) for k in range(c) for i in range(A)]
        assert got==ref,[(i,v,w) for i,(v,w) in enumerate(zip(got,ref)) if v!=w][:4]
    D['exact_dense_checks']=3*A*c
    Path(f'C26-CONCRETE-CIRCUIT-d{d}'+('' if variant=='c26' else '-'+variant)+('-integral' if integral else '')+'.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
if __name__=='__main__':verify(int(sys.argv[1]) if len(sys.argv)>1 else 14,sys.argv[2] if len(sys.argv)>2 else 'c26','--integral' in sys.argv)
