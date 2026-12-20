"""Portable standard-library exact verifier for the stock six-square theorem."""
import argparse, gzip, json, math, re, subprocess, tempfile
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from types import SimpleNamespace
def load(path):
    if path.suffix=='.json':
        d=json.loads(path.read_text())
        m,n,p=d['n']
        Z=[{} for _ in range(d['m'])]
        for eq in d['elements']:
            l,r=eq.replace(" ","").split("=")
            i,k=(int(x)-1 for x in l[1:])
            for sg,co,j in re.findall(r'([+-]?)((?:[0-9]+(?:/[0-9]+|\.[0-9]+)?)?)(?:\*)?m(\d+)',r):
                Z[int(j)-1][k*m+i]=F((sg or "+")+(co or "1"))
        return (m,n,p),[(F(1),{i:F(v) for i,v in enumerate(u) if v},
                        {i:F(v) for i,v in enumerate(vv) if v},z)
                        for u,vv,z in zip(d['u'],d['v'],Z)]
    with gzip.open(path,"rt") as f:
        h,m,n,p,r=f.readline().split()
        assert h=="FMMQ1"
        S=[]
        for l in f:
            it=iter(map(int,l.split()))
            w=F(next(it),next(it))
            V=tuple({next(it):F(next(it)) for _ in range(next(it))} for _ in range(3))
            assert next(it,None) is None
            S.append((w,*V))
        assert len(S)==int(r)
        return tuple(map(int,(m,n,p))),S

def verify(dims,S):
    m,n,p=dims
    D=defaultdict(F)
    for w,A,B,C in S:
        for (i,u),(j,v),(k,z) in product(A.items(),B.items(),C.items()):
            D[(i,j,k)]+=w*u*v*z
    for i,j,k in product(range(m),range(n),range(p)):
        D[(i*n+j,j*p+k,k*m+i)]-=1
    assert not any(D.values()), (dims,len(S),next((v for v in D.items() if v[1]),None))

def norm(v):
    if not v:return (F(1),{})
    x=v[min(v)]
    return x,{i:u/x for i,u in v.items()}

def sub(A,B,t):
    for k,v in B.items():
        z=A.get(k,0)-t*v
        if z:A[k]=z
        elif k in A:del A[k]

e=SimpleNamespace(load=load,verify=verify,norm=norm,sub=sub)

def rep(T,h):
    S=[]
    for w,*Q in T:
        R=[]
        for U in Q[h:]+Q[:h]:
            z,W=e.norm(U);w*=z;R.append(tuple(sorted(W.items())))
        S.append((w,*R))
    return S

def mod(a,p=1009):return a.numerator*pow(a.denominator,-1,p)%p
def scaled(T):
    return [(tuple((i,w*x)for i,x in a),b,c)for w,a,b,c in T]

def norm(S,R):
    # Fix the leading entry of B and C, leaving the full weighted A.
    out={}
    for i,Q in R.items():
        U=[dict(v)for v in S[i]]
        Z=[v.copy()for v in Q]
        for h in (1,2):
            k=S[i][h][0][0];c=Z[h].get(k,0)/U[h][k]
            for j,u in U[h].items():Z[h][j]=Z[h].get(j,0)-c*u
            for j,u in U[0].items():Z[0][j]=Z[0].get(j,0)+c*u
        for h,W in enumerate(Z):
            for j,x in W.items():
                if x:out[i,h,j]=x
    return out

def dcheck(S,V):
    residual=defaultdict(F)
    K=(36**2,36,1)
    for (i,h,j),t in V.items():
        a,b=(h+1)%3,(h+2)%3
        for (u,x),(v,y)in product(S[i][a],S[i][b]):
            residual[K[h]*j+K[a]*u+K[b]*v]+=t*x*y
    return not any(residual.values())

def gauges(S,mask):
    G=[]
    for h in range(3):
        j=(h+1)%3
        if not (mask>>h&1 and mask>>j&1):continue
        for a,b in product(range(6),repeat=2):
            R={}
            for i,Q in enumerate(S):
                W=[{}for _ in range(3)]
                for k,v in Q[h]:
                    u,k=divmod(k,6)
                    if k==a:W[h][6*u+b]=v
                for k,v in Q[j]:
                    u,k=divmod(k,6)
                    if u==b:W[j][6*a+k]=-v
                R[i]=W
            G.append((('vertex',h,a,b),norm(S,R)))
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        if not (mask>>a&1 and mask>>b&1):continue
        J=defaultdict(list)
        for i,Q in enumerate(S):J[tuple(sorted(e.norm(dict(Q[h]))[1].items()))].append(i)
        for K in J.values():
            for i,j in product(K,repeat=2):
                if i==j:continue
                q,r=e.norm(dict(S[i][h]))[0],e.norm(dict(S[j][h]))[0]
                R={i:[{}for _ in range(3)],j:[{}for _ in range(3)]}
                R[i][a]={k:(r/q)*x for k,x in S[j][a]}
                R[j][b]={k:-x for k,x in S[i][b]}
                G.append((('shared',h,i,j),norm(S,R)))
    assert all(all(mask>>h&1 for _,h,_ in V)and dcheck(S,V)for _,V in G)
    return G
def add(A,B,c):
    e.sub(A,B,-c)

class Basis:
    def __init__(self):
        self.P={}
    def clone(self):
        Q=Basis();Q.P=self.P.copy()
        return Q
    def residue(self,X):
        X=dict(X)
        for p,(A,R) in self.P.items():
            t=X.get(p,0)
            if t:e.sub(X,A,t)
        return X
    def append(self,X,j):
        X=dict(X);Q={j:F(1)}
        for p,(A,R) in self.P.items():
            t=X.get(p,0)
            if t:e.sub(X,A,t);e.sub(Q,R,t)
        if not X:return Q
        p=min(X);a=X[p]
        self.P[p]=({i:v/a for i,v in X.items()},{i:v/a for i,v in Q.items()})
        return None
    def coordinates(self,X):
        X=dict(X);Q={}
        for p,(A,R) in self.P.items():
            t=X.get(p,0)
            if t:e.sub(X,A,t);add(Q,R,t)
        assert not X
        return Q
def clean(A):
    A=list(map(F,A))
    while A and not A[-1]:A.pop()
    return tuple(A)

def plus(A,B,t=1):
    return clean([(A[i]if i<len(A)else 0)+t*(B[i]if i<len(B)else 0)for i in range(max(len(A),len(B)))])

def mul(A,B):
    if not A or not B:return ()
    W=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):W[i+j]+=x*y
    return clean(W)

def val(A,x):return sum(a*x**i for i,a in enumerate(A))

polyclean=clean
def sparse_clean(R):return {j:v for j,v in R.items()if v}

def packet_replay(T,q,P,I):
    # Multiply all denominators before comparing each local exact polynomial
    # coefficient, without differentiating or running the curve recovery.
    expected=defaultdict(F)
    q3=mul(mul(q,q),q)
    for i in I:
        w,*V=T[i]
        for (u,a),(v,b),(r,c)in product(*(X.items()for X in V)):
            for j,x in enumerate(q3):expected[j,u,v,r]+=w*a*b*c*x
    got=defaultdict(F)
    for i in I:
        for (u,a),(v,b),(r,c)in product(*(X.items()for X in P[i])):
            V=mul(mul(a,b),c)
            for j,x in enumerate(V):got[j,u,v,r]+=x
    assert sparse_clean(expected)==sparse_clean(got)
    return len(sparse_clean(got))
def check(R):
    den=math.lcm(*(x[1]for x in R));A=[0]*46656
    for a,b,U,V,W in R:
        s=a*(den//b)
        for i,u in U:
            for j,v in V:
                h=(36*i+j)*36;c=s*u*v
                for k,w in W:A[h+k]+=c*w
    for i in range(36):
        for j in range(36):
            for k in range(36):
                c=den*int(i%6==j//6 and j%6==k//6 and k%6==i//6)
                assert A[(36*i+j)*36+k]==c,(i,j,k,A[(36*i+j)*36+k],c)
    return den
def basis0(A):
    G=gauges(A,7);B=Basis();labels=[];V=[]
    for i,(tag,D) in enumerate(G):
        if B.append(D,i)is None:
            if tag[0]=='shared':labels.append(tag);V.append(D)
    return B,labels,V

def tangent(A,L):
    q,P=present(L);J=changes(P,q);P=recover(P,L['mode']);D={}
    for i in J:
        X=[]
        for h,U in enumerate(P[i]):
            c=dict(A[i][h]);k=next(j for j,w in U.items()if w[0])
            ratio=c[k]/U[k][0]
            assert {j:ratio*w[0]for j,w in U.items()if w[0]}==c
            X.append({j:ratio*((w[1]if len(w)>1 else F(0))-q[1]*w[0])for j,w in U.items()})
        D[i]=X
    V=norm(A,D);assert dcheck(A,V)
    return V

def compact(A,V):
    J=[{i for i,h,j in W}for W in V];Q={}
    D=[poly(A,scalar([W],[1]))[2]for W in V]
    for i,j in combinations_with_replacement(range(len(V)),2):
        if not (J[i]&J[j]):continue
        if i==j:U=D[i]
        else:
            U=poly(A,scalar([V[i],V[j]],[1,1]))[2]
            add(U,D[i],-1);add(U,D[j],-1)
        if U:Q[i,j]=U
    return Q
def add(A,B,c=F(1)):
    for i,x in B.items():
        v=A.get(i,0)+c*x
        if v:A[i]=v
        else:A.pop(i,None)

def poly(S,D):
    Q=[{}for _ in range(4)]
    for i,H in enumerate(S):
        W=D.get(i)
        if W is None:continue
        for h in range(1,8):
            P=[W[j].items()if h>>j&1 else H[j]for j in range(3)]
            if not all(P):continue
            R=Q[h.bit_count()]
            for (j,a),(k,b),(l,c) in product(*P):
                u=(36*j+k)*36+l;v=R.get(u,0)+a*b*c
                if v:R[u]=v
                else:R.pop(u,None)
    return Q

def scalar(X,r):
    K={}
    for d,w in zip(X,r):
        for (i,h,j),t in d.items():
            W=K.setdefault(i,[{}for _ in range(3)]);add(W[h],{j:t},w)
    return {i:W for i,W in K.items()if any(W)}
def format0(T,s,p):
    def form(U):return ' '.join(map(str,[len(U),*(k for i,v in U for k in (i,mod(v,p)))]))
    R=[f'{len(T)} {p} {s}']
    for w,a,b,c in T:
        R.append(' '.join(map(form,([(i,w*x)for i,x in a],b,c))))
    return '\n'.join(R)+'\n'
def quotient(T,s,p,D,backend):
    A=[str(len(D))]+[' '.join(map(str,[len(t),*(v for i,x in sorted(t.items())for v in (i,mod(x,p)))]))for t in D]
    R=subprocess.run([str(backend)],input=format0(T,s,p)+'\n'.join(A)+'\n',
          text=True,capture_output=True,check=True)
    U=[];V=[];K=None
    for line in R.stdout.splitlines():
        p0,*w=line.split();q=list(map(int,w))
        if p0=='RES':
            U.append(dict(zip(q[::2],q[1::2])))
        elif p0=='SOL':
            V.append({tuple(q[i:i+3]):q[i+3]for i in range(0,len(q),4)})
        else:assert p0=='RANK';K=q
    assert len(D)==len(U)==len(V) and K
    return U,V,K

def kernel(A,p,k):
    H=[list(map(lambda x:x%p,r))for r in A if any(r)];C=[];n=0
    for i in range(k):
        j=next((j for j in range(n,len(H))if H[j][i]),None)
        if j is None:continue
        H[j],H[n]=H[n],H[j];u=pow(H[n][i],-1,p);H[n]=[u*x%p for x in H[n]]
        for j in range(len(H)):
            if j!=n and H[j][i]:
                a=H[j][i];H[j]=[(x-a*y)%p for x,y in zip(H[j],H[n])]
        n+=1;C.append(i)
    return H[:n],C

BASE=Path('stock.fmm.gz')
CURVE=Path('curves.json')
CONE=Path('basis.json')

def present(L):
    d,T=e.load(BASE)
    q=tuple(map(F,L['denominator']))
    H={i:[{j:tuple(map(F,p))for j,p in W}for W in V]for i,V in L['changed']}
    P=[]
    for i,(_, *W) in enumerate(T):
        Z=H.get(i)
        if Z is None:Z=[{j:tuple(x*y for y in q)for j,x in V.items()}for V in W]
        P.append([Z[(h+L['mode'])%3]for h in range(3)])
    return q,P

def changes(P,q):
    return {i for i,V in enumerate(P)if any(any(plus(c,q,-c[0])for c in W.values())for W in V)}

def recover(P,m):
    return [[Z[(j-m)%3]for j in range(3)]for Z in P]

old=SimpleNamespace(basis0=basis0,tangent=tangent)

def verify_quad(backend):
    S=e.load(BASE)[1];T=rep(S,0);A=scaled(T);B,Tg,V=basis0(A)
    assert len(B.P)==153 and len(V)==48
    for L in json.loads(CURVE.read_text()):
        W0=tangent(A,L);assert B.append(W0,len(B.P))is None
        Tg.append(('curve',L['mode'],*L['parameter']));V.append(W0)
    assert len(B.P)==159
    assert list(map(list,Tg))==json.loads(CONE.read_text())[0]['basis']
    W=compact(A,V)
    R0,X0,Q=quotient(T,7,101,list(W.values()),backend)
    assert Q[3:6]==[16218,16059,159]
    J0=sorted(set().union(*(R.keys()for R in R0)))
    M,P=kernel([[R.get(j,0)for R in R0]for j in J0],101,len(W))
    assert len(W)==118 and len(P)==12
    return dict(jacobian_mod_101=Q[4],rational_independent_verified_kernel=len(B.P),
                quadratic_append_rank_mod_101=Q[4]+len(P))
STARS={46:(0,23),44:(2,21),28:(5,34),30:(7,32),12:(18,37),14:(16,39)}
# curve: (common mode, altered endpoint, unaffected endpoint, helper, leaf orientation)
PATCH={1:(1,106,147,1,32),3:(2,107,148,2,0),5:(0,105,149,0,16)}


def pscale(U,r):
    return {i:t for i,v in U.items()if(t:=mul(v,r))}
def padd(U,V):
    return {i:x for i in U.keys()|V.keys()if(x:=plus(U.get(i,()),V.get(i,())))}
def pcross(U,V):
    u=next(i for i,v in sorted(U.items())if v[0]);assert V.get(u,(0,))[0]
    assert pscale(U,V[u])==pscale(V,U[u])
    return u

def get_curves(T,labels):
    seen=set();C=[]
    for i,L in enumerate(json.loads(CURVE.read_text())):
        q,R=present(L);J=changes(R,q);P=recover(R,L['mode'])
        assert q[0]==1 and not seen&J;seen|=J
        W={}
        for j in sorted(J):
            v=[]
            for U,V in zip(T[j][1:],P[j]):
                k=min(U);g=U[k]/V[k][0]
                z=pscale(V,(g,));assert {k:a[0]for k,a in z.items()if a[0]}==U
                v.append(z)
            W[j]=v
        before=packet_replay(T,q,W,J)
        compensation=None
        if i in PATCH:
            h,s,r,v,leaf=PATCH[i];a,b=(h+1)%3,(h+2)%3
            assert labels[leaf]==('shared',a,v,s) and r not in J and {v,s}<=J
            u=pcross(W[v][a],W[s][a])
            # With all scalar weights 1, W[s,h] <- W[s,h] + eps*t*W[v,h],
            # and W[v,b] <- W[v,b] - eps*t*W[v,a][u]/W[s,a][u]*W[s,b].
            R=pscale({k:(x,)for k,x in T[r][h+1].items()},q)
            opts=[F(sign)for sign in(-1,1) if pscale(R,(F(1),))==padd(W[s][h],pscale(W[v][h],(F(0),F(sign))))]
            assert len(opts)==1;eps=opts[0]
            N=pscale(W[v][a],(F(1),));M=pscale(W[s][a],(F(1),))
            g=N[u][0]/M[u][0];assert N==pscale(M,(g,))
            W[s][h]=R
            W[v][b]=padd(W[v][b],pscale(W[s][b],(F(0),-eps*g)))
            compensation=(leaf,eps,g)
        # Recompute the complete polynomial identity after compensation.
        after=packet_replay(T,q,W,J)
        # Every changed native common ray globally remains its original line.
        checked=set()
        for _,h,s,r in labels:
            for j in(s,r):
                if j not in J or (j,h)in checked:continue
                pcross(W[j][h],{k:(x,)for k,x in T[j][h+1].items()});checked.add((j,h))
        C.append((q,W,compensation,before,after,len(checked)))
    return C

def dag(labels):
    deps=set()
    for i,(_,h,s,r) in enumerate(labels):
        for j,(_,k,x,y) in enumerate(labels):
            if (h==(k+1)%3 and x in(s,r))or(h==(k+2)%3 and y in(s,r)):
                assert i!=j;deps.add((i,j))
    both={tuple(sorted((i,j)))for i,j in deps if (j,i)in deps}
    assert both=={tuple(sorted((i,j)))for i,L in STARS.items()for j in L}
    dag={(i,j)for i,j in deps if (j,i)not in deps}
    order=[];todo=set(range(48))
    while todo:
        step=sorted(todo-{j for i,j in dag if i in todo})
        assert step;order+=step;todo.difference_update(step)
    return order,dag,both

def ray_sub(T,label,v):
    _,h,i,j=label;a,b=(h+1)%3,(h+2)%3
    g,R=e.norm(T[i][h]);k,S=e.norm(T[j][h]);assert R==S
    X=T[j][a];Y=T[i][b]
    T[i][a]=dict(T[i][a]);e.sub(T[i][a],X,-v)
    T[j][b]=dict(T[j][b]);e.sub(T[j][b],Y,v*g/k)
    assert T[i][a] and T[j][b]

def chart(T,C,labels,order,x,u):
    assert all(not(x[i]*x[j])for i,L in STARS.items()for j in L)
    W=[[dict(Z)for Z in Y]for _,*Y in T]
    for (q,V,*_),s in zip(C,u):
        d=val(q,s);assert d
        for k,R in V.items():
            W[k]=[{i:a/d for i,p in S.items()if(a:=val(p,s))}for S in R]
    for k in order:
        if x[k]:ray_sub(W,labels[k],x[k])
    return [(F(1),*V)for V in W]

def dchart(T,C,labels,ledger):
    A=scaled(rep(T,0));B,Q,V=old.basis0(A)
    assert Q==labels and len(B.P)==153
    # Check that each actual raw-coordinate shear scales the intended tangent.
    for k,(_,h,i,j) in enumerate(labels):
        a,b=(h+1)%3,(h+2)%3
        r0,Ui=e.norm(T[i][h+1]);r1,Uj=e.norm(T[j][h+1]);assert Ui==Uj
        def scale(s,u):
            v=dict(A[s][u]);p=min(v)
            return v[p]/T[s][u+1][p]
        D={i:[{}for _ in range(3)],j:[{}for _ in range(3)]}
        D[i][a]={z:scale(i,a)*x for z,x in T[j][a+1].items()}
        D[j][b]={z:-scale(j,b)*r0/r1*x for z,x in T[i][b+1].items()}
        W=norm(A,D);p=min(V[k]);r=W[p]/V[k][p]
        assert r and W=={z:r*x for z,x in V[k].items()}
    X=[]
    for i,((q,W,co,*_),L) in enumerate(zip(C,json.loads(CURVE.read_text()))):
        W0=old.tangent(A,L)
        R={}
        for j,Z in W.items():
            R[j]=[]
            for h,U in enumerate(Z):
                k=min(dict(A[j][h]));r=dict(A[j][h])[k]/U[k][0]
                R[j].append({k:r*((u[1]if len(u)>1 else F(0))-q[1]*u[0])for k,u in U.items()})
        W1=norm(A,R);assert dcheck(A,W1)
        if co is not None:
            leaf,_,_=co
            p=min(V[leaf]);delta=(W1.get(p,0)-W0.get(p,0))/V[leaf][p]
            D=dict(W0);e.sub(D,V[leaf],-delta);assert D==W1
            X.append((i,leaf,str(delta)))
        else:assert W1==W0
        assert B.append(W1,len(B.P))is None
    assert len(B.P)==159
    assert X==[(1,32,'1'),(3,0,'-1'),(5,16,'1')]
    # Substitute old curve correction into all saved quadrics.
    old_to_new={48+i:(l,F(d))for i,l,d in X}
    S=[]
    for eq in ledger['equations']:
        Z={}
        for (i,j),q in eq:
            p=[(i,F(1))]+[(t,v)for t,(k,v)in old_to_new.items()if k==i]
            r=[(j,F(1))]+[(t,v)for t,(k,v)in old_to_new.items()if k==j]
            for (a,x),(b,y)in product(p,r):
                k=tuple(sorted((a,b)));Z[k]=Z.get(k,0)+F(q)*x*y
        S.append({j:q for j,q in Z.items()if q})
    assert len(S)==12 and {next(iter(z))for z in S if len(z)==1}=={tuple(sorted((i,j)))for i,L in STARS.items()for j in L}
    return X

def chart_main(args):
    d,T=e.load(BASE);assert d==(6,6,6) and len(T)==153 and all(w==1 for w,*_ in T)
    e.verify(d,T)
    L=json.loads(CONE.read_text())[0];labels=list(map(tuple,L['basis'][:48]))
    C=get_curves(T,labels);order,S,M=dag(labels);changes0=dchart(T,C,labels,L)
    hist=Counter()
    for mask in range(64):
        v={j for b,(i,K)in enumerate(STARS.items())for j in(K if mask>>b&1 else(i,))}
        hist[159-len(v)]+=1
        for t in range(args.samples):
            x=[F(0)if k in v else F((-1)**((k+mask+t)%2)*(1+(k+3*mask+2*t)%5),11+t)for k in range(48)]
            u=[F((-1)**((j+mask+t)%2)*(1+(2*j+mask+t)%3),7+t)for j in range(6)]
            W=chart(T,C,labels,order,x,u)
            D=[]
            for w,*X in W:
                R=[]
                for U in X:
                    l=math.lcm(*(z.denominator for z in U.values()));w/=l
                    R.append([(k,int(z*l))for k,z in U.items()])
                D.append((w.numerator,w.denominator,*R))
            assert check(D)
    print(json.dumps(dict(branch_dimensions=sorted(hist.items()),symbolic_patches=[(x[3],x[4],x[5])for x in C],
        compensated_curve_derivatives=changes0,star_edges=sorted(M),acyclic_dependency_edges=sorted(S),
        schedule=order,branch_samples=64*args.samples,brent_coefficients_checked=64*args.samples*46656,
        normalized_variables=16218,jacobian_rank=16059,geometric_completed_local_model='six disjoint two-arm stars plus 141 free coordinates'),sort_keys=True,indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--samples',type=int,default=3)
    p.add_argument('--quadrics',type=Path)
    p.add_argument('--quad-only',action='store_true')
    a=p.parse_args()
    if a.quadrics:
        R=verify_quad(a.quadrics.absolute())
        print(json.dumps(R,sort_keys=True),flush=True)
    if not a.quad_only:chart_main(a)
