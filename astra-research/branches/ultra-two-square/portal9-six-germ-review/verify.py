"""Standalone certificate: full normalized Brent germ of the rank-153 six-cube portal."""
import argparse, gzip, hashlib, json, math, subprocess, tempfile
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import base as X

AUX=[48,49,50,51,52,53,54,55,56,57,58,59]
SGN={48:-1,49:-1,50:1,51:1,52:1,53:-1,54:0,55:1,56:-1,57:1,58:-1,59:-1}
CORR={54:{21:-1},55:{32:1},59:{0:-1,5:1}}
REQ={8:{50,52,53,56,57,58},9:{50,52,53,56,57,58},12:{50,56,57},13:{50,56,57},14:{52,53,58},15:{52,53,58}}
Z=(0,)*12
P54=(0,)*6+(1,)+(0,)*5
P59=(0,)*11+(1,)
D54={Z:F(1),tuple(2*a for a in P54):F(-1)}
ONE={Z:F(1)}

def add(A,B,c=F(1)):
    for k,v in B.items():
        x=A.get(k,0)+c*v
        if x:A[k]=x
        elif k in A:del A[k]
    return A

def plus(A,B):return tuple(a+b for a,b in zip(A,B))
def mul(A,B):
    R={}
    for (a,x),(b,y)in product(A.items(),B.items()):
        k=plus(a,b);v=R.get(k,0)+x*y
        if v:R[k]=v
        elif k in R:del R[k]
    return R

def vscale(A,x):return {j:v for j,U in A.items()if (v:=mul(U,x))}
def vadd(A,B):
    W={}
    for j in A.keys()|B.keys():
        U=add(A.get(j,{}).copy(),B.get(j,{}))
        if U:W[j]=U
    return W

def vp(A,B):
    if not A or A.keys()!=B.keys():return False
    p=min(A)
    return all(mul(u,B[p])==mul(B[j],A[p])for j,u in A.items())

def vanish(A,d):
    W={};K={AUX.index(j)for j in d}
    for p,U in A.items():
        q=tuple(0 if i in K else j for i,j in enumerate(p));add(W.setdefault(q,{}),U)
    return {p:U for p,U in W.items()if U}

def reverse(N):
    G=defaultdict(dict)
    for p,U in N.items():
        for (i,h,j),v in U.items():G[i,h].setdefault(j,{})[p]=v
    return G

def eval_laurent(P,x):
    y=F(0)
    for p,a in P.items():
        for v,k in zip(x,p):
            if k:a*=v**k
        y+=a
    return y

def tensor(N,pristine):
    G=[defaultdict(dict) for _ in range(3)]
    for p,R in N.items():
        for (i,h,j),x in R.items():G[h][i].setdefault(p,{})[j]=x
    T={};total=0;products=0
    for i in range(153):
        for (p,A),(q,B),(r,C)in product(*(H[i].items()for H in G)):
            h=plus(plus(p,q),r);Y=T.setdefault(h,{});total+=1
            for (i0,a),(j0,b),(k0,c)in product(A.items(),B.items(),C.items()):
                k=(36*i0+j0)*36+k0;s=Y.get(k,0)+a*b*c;products+=1
                if s:Y[k]=s
                elif k in Y:del Y[k]
    supp={(36*(6*i+j)+6*j+k)*36+6*k+i for i,j,k in product(range(6),repeat=3)}
    assert len(supp)==216
    D=mul(mul(D54,D54),D54)
    for k,c in D.items():assert T[k]=={j:c for j in supp}
    assert all(not W for k,W in T.items()if k not in D)
    return len(T),total,products

def derm(N,v):
    k=AUX.index(v);h=AUX.index(54);T=defaultdict(lambda:[{},{},{}])
    for p,U in N.items():
        if p[h]!=int(v==54):continue
        c=(p[k]*SGN[v])if v!=54 else 1
        if c:
            for (i,j,l),x in U.items():add(T[i][j],{l:x},c)
    return T

def diff(S,V):
    R={}
    for (i,h,j),t in V.items():
        a=(h+1)%3;b=(h+2)%3;W=(36*36,36,1)
        for (u,x),(v,y)in product(S[i][a],S[i][b]):
            k=W[h]*j+W[a]*u+W[b]*v;add(R,{k:t*x*y})
    return R

def reps(X0,Y0):
    r=min(X0);assert X0[r] and Y0[r] and X0.keys()==Y0.keys();g=X0[r]/Y0[r]
    assert all(x==g*Y0[j]for j,x in X0.items());return g

def flip(T,label,t):
    _,h,i,j=label;a,b=(h+1)%3,(h+2)%3;g=reps(T[i,h],T[j,h]);
    add(T[i,a],T[j,a],t);add(T[j,b],T[i,b],-g*t)

def adjust(G):
    H=G.copy()
    H[145,2]=vadd(vscale(G[145,2],D54),vscale(G[6,2],{plus(P54,P54):F(1)}))
    assert vp(H[145,2],G[104,2])
    j=min(G[107,0]);assert set(G[2,0])==set(G[107,0]) and vp(G[2,0],G[107,0])
    C=mul(add({P59:F(1)},ONE,-1),add({P59:F(1)},ONE,-1))
    H[107,2]=vadd(vscale(G[107,2],mul({P59:F(1)},G[107,0][j])),vscale(G[2,2],mul(C,G[2,0][j])))
    assert vp(H[107,2],G[148,2]);return H

def maximal(edge):
    A=[set()for _ in range(60)]
    for i,j in edge:A[i].add(j);A[j].add(i)
    U=set(range(60));P=[]
    while U:
        C=set();V={min(U)}
        while V:
            j=V.pop()
            if j not in C:C.add(j);V.update(A[j]-C)
        U-=C
        faces=[]
        for s in product((False,True),repeat=len(C)):
            B={j for j,t in zip(sorted(C),s)if t}
            if not any(A[j]&B for j in B)and all(A[j]&B for j in C-B):faces.append(sorted(B))
        P.append(faces)
    return sorted(sorted(k for A0 in I for k in A0)for I in product(*P))

def verify_faces(N,L,edge,faces):
    H=adjust(reverse(N));C={i for i,(_,h,j,k)in enumerate(L)if vp(H[j,h],H[k,h])}
    assert C|REQ.keys()==set(range(48)) and not C&REQ.keys()
    assert all(not ((h==0 and 6 in (i,j))or(h==1 and 2 in (i,j)))for _,h,i,j in L)
    for r,U in REQ.items():
        _,h,i,j=L[r];G=reverse(vanish(N,U));assert vp(G[i,h],G[j,h]);assert all(tuple(sorted((r,t)))in edge for t in U)
    order,first,twoway=X.dag(L);assert twoway<=edge
    assert all(order.index(i)<order.index(j)for i,j in first)
    dims=Counter();rays=0
    for a,H in enumerate(faces):
        W=set(H);dims[105+len(H)]+=1
        u=tuple((F((-1)**a,2+(a%7))if j==54 else F(5+i%8,8+a%5))if j in W else (F(0) if j==54 else F(1))for i,j in enumerate(AUX));d=1-u[6]**2
        T={k:{i:x/d for i,V in P.items()if (x:=eval_laurent(V,u))}for k,P in reverse(N).items()}
        flip(T,L[21],u[6]**2/d);flip(T,L[0],-(u[11]-1)**2/u[11]);
        for r in order:
            if r in W:flip(T,L[r],F((-1)**r,2+r%7));rays+=1
        rows=[]
        for i in range(153):
            w=F(1);V=[]
            for h in range(3):
                U=T[i,h];d=math.lcm(*(x.denominator for x in U.values()));w/=d
                V.append(tuple((j,int(x*d))for j,x in U.items()))
            rows.append((w.numerator,w.denominator,*V))
        X.check(rows)
    return sorted(dims.items()),rays

def run(backend):
    d,S=X.load(Path('portal9.fmm.gz'));assert d==(6,)*3;X.verify(d,S);T=X.rep(S,0);A=X.scaled(T)
    q=json.load(gzip.open('twelve-chart.json.gz','rt'));assert q['axes']==AUX
    N={tuple(k):{tuple(z):F(v)for z,v in W}for k,W in q['tape']};
    graph=json.loads(Path('graph-and-faces.json').read_text());E=set(map(tuple,graph['obstruction_edges']));assert len(E)==36
    H=reverse(N);u=(F(1),)*6+(F(0),)+(F(1),)*5
    assert all({j:y for j,x in H[i,h].items()if (y:=eval_laurent(x,u))}==dict(A[i][h])for i in range(153)for h in range(3))
    B,L,V=X.basis0(A);assert len(B.P)==153 and len(L)==len(V)==48
    d,stock=X.load(Path("stock.fmm.gz"));X.verify(d,stock);assert all(w==1 for w,*_ in stock)
    U={(i,h):W.copy()for i,(_, *M) in enumerate(stock)for h,W in enumerate(M)}
    flip(U,L[9],F(1));assert X.rep([(F(1),*(U[i,h]for h in range(3)))for i in range(153)],0)==T
    for h in AUX:
        D=X.norm(A,derm(N,h));assert not diff(A,D) and B.append(D,len(B.P))is None
        for k,r in CORR.get(h,{}).items():add(D,V[k],-r)
        V.append(D)
    assert len(B.P)==165 and len(V)==60
    # The chart gives the structural upper containment on quadratic initial forms.
    # The lower rank check needs just one prime: both J ranks already agree.
    P=X.compact(A,V);R,_,J=X.quotient(T,7,101,list(P.values()),backend)
    assert J[3:6]==[16218,16053,165] and len(P)==236
    K=sorted(set().union(*(U.keys()for U in R)));_,piv=X.kernel([[v.get(i,0)for v in R]for i in K],101,len(R));assert len(piv)==36
    faces=maximal(E);assert faces==graph['maximal_faces'] and len(faces)==144
    t,n,z=tensor(N,A);hist,rays=verify_faces(N,L,E,faces)
    assert [list(x)for x in hist]==graph['component_dimensions'] and rays==graph['exact_specialization_shared_rays']
    return dict(local_dimension=155,tangent_dimension=165,components=hist,quadratic_obstruction_rank=36,jacobian_mod_101=16053,
       full_transcript_equations=t*46656,coefficient_contributions=z,rank_one_Laurent_atoms=n,
       exact_face_Brent=46656*len(faces),face_shared_rays=rays)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--backend');a=a.parse_args()
    if a.backend:Q=run(Path(a.backend).resolve())
    else:
        with tempfile.TemporaryDirectory()as d:
            p=Path(d)/'obstruct';subprocess.run(['c++','-std=c++17','-O2','obstruct.cpp','-o',str(p)],check=True);Q=run(p)
    print(json.dumps(Q,sort_keys=True))
