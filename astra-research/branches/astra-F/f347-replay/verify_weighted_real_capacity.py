from pathlib import Path
from itertools import product
import sys,json,random,ast
sys.dont_write_bytecode=True
branch=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(branch/'f340-replay'))
from exact_pencil_utils import *

# Reuse only independently replayed algebraic one-/two-bridge functions,
# without running earlier replay entry points or touching their result files.
for path,names in [
    ('f344-replay/verify_singular_bridge_and_eval_cut.py',{'L','single','canon_pair','pair'}),
    ('f346-replay/verify_real_mixed_bridges.py',{'template'})]:
    a=ast.parse((branch/path).read_text())
    a.body=[x for x in a.body if isinstance(x,ast.FunctionDef) and x.name in names]
    exec(compile(a,path,'exec'),globals())

def real_primary(k,c):
    B=[[Q(0),Q(-1)],[Q(1),Q(c)]]
    J=blockdiag([B]*k)
    for i in range(2*k-2):J[i][i+2]=Q(1)
    return J

def modal_group(spec):
    ks=[];base=[];tiers=[];vk=[];n=0
    for ci,lengths in spec:
        L=sum(lengths);ks.append(real_primary(L,ci))
        for j,k in enumerate(lengths):
            tiers.extend([len(lengths)-j-1]*(2*k))
            base.append(real_primary(k,ci))
        vk.append(n+2*L-2);n+=2*L
    u=zeros(n)
    for pos in vk:u[pos]=Q(1)
    return blockdiag(ks),blockdiag(base),tiers,u

cache={}
def host(spec,k,l,t):
    # l=0 denotes virtual output; k=0 is the transpose variant.
    if k==0:
        A,B,T=host(spec,l,0,t)
        return tr(A),tr(B),[(a,b,inp,out)for a,b,out,inp in T]
    if not spec:
        if l==0:
            A,B,T,_=single(k,'R')
        else:
            A,B,T,_=pair(k,l,t)
        return A,B,T
    key=tuple((c,tuple(ss))for c,ss in spec)
    if (key,k,l) not in cache:
        J,Jold,tiers,u=modal_group(spec)
        A0,B0,A,B,W,WiA,eig,_=template(k,l,J,u)
        d=len(Jold)
        for i in range(d):B0[k+i][k+1:k+1+d]=Jold[i]
        cache[key,k,l]=A0,B0,W,WiA,eig,tiers
    A0,B0,W,WiA,eig,tiers=cache[key,k,l]
    h=max(tiers)+1;D=len(A0)
    sl=[Q(1)]*k+[t**(j+1)for j in tiers]+[t**(h+1)]*(l+1)
    sr=[Q(1)]*(k+1)+[t**(-j-1)for j in tiers]+[t**(-h-1)]*l
    tape=[]
    for j,e in enumerate(eig):
        oo=[sl[i]*W[i][j]for i in range(D)]
        vv=[sr[i]*WiA[j][i]for i in range(D)]
        tape.append((Q(1),e,oo if l else oo[:-1],vv))
    return A0 if l else A0[:-1],B0 if l else B0[:-1],tape

def spare(spec,t):
    J,Jold,tiers,u=modal_group(spec);n=len(J)
    key=tuple((c,tuple(ss))for c,ss in spec)
    if key not in cache:cache[key]=cyclic_real_feedback(J,u)
    roots,W,Wi,B=cache[key]
    s0=[t**j for j in tiers];W=mm(diag(s0),W);Wi=mm(Wi,diag([1/x for x in s0]))
    tape=[(Q(1),z,[row[j]for row in W],Wi[j]) for j,z in enumerate(roots)]
    j0=next(j for j in range(n)if any(B[i][j]for i in range(n)))
    xx=[row[j0]for row in B];i0=next(i for i,x in enumerate(xx)if x)
    yy=[x/xx[i0]for x in B[i0]]
    assert [[x*y for y in yy]for x in xx]==B
    tape.append((Q(0),Q(-1),[x*y for x,y in zip(s0,xx)],[x/y for x,y in zip(yy,s0)]))
    return eye(n),Jold,tape

def fixture(qR,qL,s,spec,t):
    b=min(qR,qL);a=abs(qR-qL);m=max(len(z)for _,z in spec)
    assert b+a+s>0 and s<b+m
    g=1
    while m>b*(g-1)+a*g+s*(g+1):g+=1
    # Allocate each nonreal primary independently.
    widths=[g-1]*b+[g]*a+[g+1]*s
    ass=[[]for _ in widths]
    for ci,ks in spec:
        v=0
        for j,w in enumerate(widths):
            got=ks[v:v+w];v+=w
            if got:ass[j].append((ci,got))
        assert v>=len(ks)
    pieces=[]
    for j in range(b):pieces.append(host(ass[j],1+(j%2),1,t))
    for j in range(a):pieces.append(host(ass[b+j],1,0,t) if qR>qL else host(ass[b+j],0,1,t))
    for G in ass[b+a:]:
        if G:pieces.append(spare(G,t))
    M=sum(len(X)for X,Y,T in pieces);N=sum(len(X[0])for X,Y,T in pieces)
    n0=m0=0;count=0;err=Q();amp=Q()
    for X,Y,T in pieces:
        mm0,nn0=len(X),len(X[0]);P=Z(mm0,nn0);Q0=Z(mm0,nn0)
        for x,y,u,v in T:
            outer=[[i*j for j in v]for i in u]
            P=add(P,scale(outer,x));Q0=add(Q0,scale(outer,y))
            amp=max(amp,(x*x+y*y)*sq(u)*sq(v))
        err+=norm2(add(P,X,-1))+norm2(add(Q0,Y,-1))
        count+=len(T);m0+=mm0;n0+=nn0
    assert (M,N)==(m0,n0) and abs(M-N)==a and count<=max(M,N)+s
    assert 0<err/t**2<(M+N+1)**(3*(M+N))
    assert amp*t**(2*g)<(M+N+1)**(6*(M+N))
    return dict(qR=qR,qL=qL,spare=s,m=m,M=M,N=N,count=count,g=g,scale=str(t),
                coeffs=2*M*N,bias2_scale=float(err/t**2),amp2_scale=float(amp*t**(2*g)))

def moments(qR,qL,auxR,auxL,h,m,L,seed):
    assert qR+auxR==qL+auxL
    p=1;q=h-1
    assert p+q==h and h>=2
    n=m*L;r=random.Random(seed);eta=Q(1,64)
    def rand(a,b):return [[Q(r.randint(-6,6),17)for _ in range(b)]for __ in range(a)]
    N=blockdiag([jordan(L)]*m)
    K=add(N,scale(rand(n,n),eta))
    F=mm(rand(n,qR+auxR),diag([eta]*qR+[Q(1)]*auxR))
    E=mm(diag([eta]*qL+[Q(1)]*auxL),rand(qL+auxL,n))
    P=eye(n);rows=[]
    for j in range(L*h):
        FF=tr(mm(P,F));EE=mm(E,P)
        rows.extend(FF[i]for i in range(len(FF))if j<L*(p-(i<qR)))
        rows.extend(EE[i]for i in range(len(EE))if j<L*(q-(i<qL)))
        P=mm(P,K)
    assert len(rows)==L*(qR*(p-1)+auxR*p+qL*(q-1)+auxL*q)<n
    v=solve(rows)[1][0]if rows else ei(n,0)
    z=Q(3);QV=inv(add(scale(eye(n),z),K,-1))
    f=mv(tr(mm(QV,F)),v);e=mv(mm(E,QV),v)
    assert sq(f)<=eta**(2*p)*sq(v)*(n+1)**(5*L*h)
    assert sq(e)<=eta**(2*q)*sq(v)*(n+1)**(5*L*h)
    return dict(qR=qR,qL=qL,auxR=auxR,auxL=auxL,h=h,m=m,L=L,moment_constraints=len(rows))

def analytic_division(seed):
    r=random.Random(seed);n=4;eta=Q(1,13)
    def rand(a,b):return [[Q(r.randint(-3,4),11)for _ in range(b)]for __ in range(a)]
    N=jordan(n);K=add(N,scale(rand(n,n),eta));J=eye(n)
    Lj=[J,scale(rand(n,n),eta),scale(rand(n,n),eta)]
    Rj=[scale(mm(Lj[0],K),-1)]
    for j in range(1,len(Lj)):Rj.append(add(Lj[j-1],mm(Lj[j],K),-1))
    Rj.append(Lj[-1])
    dj=[add(Rj[0],N),add(Rj[1],J,-1)]+Rj[2:]
    P=eye(n);H=add(K,N,-1)
    for a in dj:
        H=add(H,mm(a,P));P=mm(P,K)
    assert not any(map(any,H))
    F=[rand(n,3)for _ in range(4)];E=[rand(3,n)for _ in range(4)]
    P=[eye(n)]
    for i in range(1,4):P.append(mm(P[-1],K))
    FS=Z(n,3);ES=Z(3,n)
    for f,e,pw in zip(F,E,P):FS=add(FS,mm(pw,f));ES=add(ES,mm(e,pw))
    for z in [Q(2),Q(3),Q(5,2)]:
        Q0=add(scale(eye(n),z),K,-1)
        F0=Z(n,3);E0=Z(3,n);HF=Z(n,3);HE=Z(3,n);R0=Z(n,n);L0=Z(n,n)
        for j in range(4):
            F0=add(F0,scale(F[j],z**j));E0=add(E0,scale(E[j],z**j));R0=add(R0,scale(Rj[j],z**j))
            if j<3:L0=add(L0,scale(Lj[j],z**j))
            for a in range(j):
                HF=add(HF,scale(mm(P[a],F[j]),z**(j-1-a)))
                HE=add(HE,scale(mm(E[j],P[a]),z**(j-1-a)))
        assert mm(L0,Q0)==R0
        assert F0==add(FS,mm(Q0,HF)) and E0==add(ES,mm(HE,Q0))
    return 3

specs=[
 (1,1,0,[(-1,[1]*4)]),(1,1,1,[(-1,[1]*5)]),(1,1,2,[(-1,[1]*5)]),
 (2,1,0,[(0,[1]*5)]),(1,2,1,[(0,[2]*4)]),(2,0,0,[(-1,[1]*5)]),
 (0,1,1,[(-1,[1]*4),(0,[2]*2)]),(1,2,2,[(-1,[1]*4),(0,[2]*2)]),
 (0,0,1,[(-1,[1]*4)])]
fixtures=[fixture(*t,e)for t in specs for e in (Q(1,8),Q(1,64))]
M=[moments(*t,387+j)for j,t in enumerate([(1,1,0,0,5,4,1),(1,1,1,1,3,5,2),
         (2,1,0,1,2,3,1),(1,0,1,2,2,4,2),(2,0,0,2,3,5,2)])]
ans=dict(status='PASS',fixtures=fixtures,moments=M,ordered_coefficients=sum(x['coeffs']for x in fixtures),
         analytic_identities=sum(analytic_division(j)for j in range(12)))
Path(__file__).with_name('result.json').write_text(json.dumps(ans,indent=2)+'\n')
print(json.dumps({k:v for k,v in ans.items()if k not in ('fixtures','moments')}))
