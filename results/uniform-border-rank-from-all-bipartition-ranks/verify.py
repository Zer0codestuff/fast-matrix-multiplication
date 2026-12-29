#!/usr/bin/env python3
"""Finite exact control of anchor and all-cut Schur identities, alternating-rank
bound, and literal polynomial rank-one evaluation-bank identity. No libraries."""
import itertools as it, json, random
from math import comb
C={}
def ck(name,test=True,n=1):
    if not test: raise AssertionError(name)
    C[name]=C.get(name,0)+n

def prod(xs):
    v=1
    for x in xs:v*=x
    return v

def idx(ds):return list(it.product(*(range(d) for d in ds)))
def zeros(a,b):return [[0]*b for _ in range(a)]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def tr(A):return [list(x) for x in zip(*A)]
def mm(A,B,p):
    BT=tr(B)
    return [[sum(x*y for x,y in zip(a,b))%p for b in BT] for a in A]
def sub(A,B,p):return [[(x-y)%p for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(A,v,p):return [[x*v%p for x in a]for a in A]
def add(A,B,p):return [[(x+y)%p for x,y in zip(a,b)]for a,b in zip(A,B)]
def entries(A):return [x for a in A for x in a]
def rk(A,p,ret=False):
    if not A or not A[0]:return [] if ret else 0
    R=[[x%p for x in a]for a in A]; m=len(R); n=len(R[0]); k=0; piv=[]
    for j in range(n):
        s=next((i for i in range(k,m) if R[i][j]),None)
        if s is None:continue
        R[k],R[s]=R[s],R[k]; inv=pow(R[k][j],-1,p)
        R[k][j:]=[x*inv%p for x in R[k][j:]]
        for i in range(k+1,m):
            c=R[i][j]
            if c:R[i][j:]=[(x-c*y)%p for x,y in zip(R[i][j:],R[k][j:])]
        piv.append(j); k+=1
        if k==m:break
    return piv if ret else k

def inv(A,p):
    n=len(A); R=[[(x%p) for x in row]+e for row,e in zip(A,eye(n))]
    for j in range(n):
        s=next(i for i in range(j,n)if R[i][j]);R[j],R[s]=R[s],R[j]
        t=pow(R[j][j],-1,p);R[j]=[x*t%p for x in R[j]]
        for i in range(n):
            if i!=j:
                c=R[i][j];R[i]=[(x-c*y)%p for x,y in zip(R[i],R[j])]
    B=[a[n:]for a in R];ck('inverse',mm(A,B,p)==eye(n),n*n);return B

def allcuts(T,ds,p):
    k=len(ds); best=(0,())
    for bits in range(1<<(k-1)):
        A=tuple(i for i in range(k) if bits>>i&1); B=tuple(i for i in range(k)if i not in A)
        IA=idx([ds[i]for i in A]); IB=idx([ds[i]for i in B]);R=[]
        for a in IA:
            row=[];tmp=[0]*k
            for i,v in zip(A,a):tmp[i]=v
            for b in IB:
                for i,v in zip(B,b):tmp[i]=v
                row.append(T[tuple(tmp)])
            R.append(row)
        rr=rk(R,p);ck('actual cut ranks')
        if rr>best[0]:best=(rr,A)
    return best

def contracted_bank(F,ds,A,base,p):
    I=tuple(i for i in range(len(ds))if i not in A); rows=[]
    for zA in idx([ds[i]for i in A]):
        row=[0]*len(next(iter(F.values())));x=[0]*len(ds)
        for j,t in zip(A,zA):x[j]=t
        for zI in idx([ds[i]for i in I]):
            for j,t in zip(I,zI):x[j]=t
            w=prod(base[j][t]for j,t in zip(I,zI))%p
            for h,y in enumerate(F[tuple(x)]):row[h]=(row[h]+w*y)%p
        rows.append(row)
    return rows

def anchor_checks():
    rng=random.Random(82203)
    for p in (101,1009):
        for r in range(2,7):
            ds=[2]*(r+1)
            for typ in ('random','cardinality'):
                F={}
                for a in idx(ds):
                    F[a]=[rng.randrange(p) for _ in range(r)]if typ=='random'else[int(sum(a)==j)for j in range(r)]
                ck('full F',rk(list(F.values()),p)==r)
                base=[[rng.randrange(1,p),rng.randrange(p)]for _ in ds]if typ=='random'else [[1,0]for _ in ds]
                A=();q=rk(contracted_bank(F,ds,A,base,p),p)
                ck('rank one start',q==1)
                while q<r:
                    best=None
                    for i in range(len(ds)):
                        if i in A:continue
                        T=tuple(sorted(A+(i,)));w=rk(contracted_bank(F,ds,T,base,p),p)
                        if w>q:best=(T,w);break
                    ck('anchor increase',best is not None);A,q=best
                ck('small full anchor',len(A)<=r-1 and q==r)

def check_model(T,ds,p,anchors=None):
    r,A=allcuts(T,ds,p);k=len(ds);B=tuple(i for i in range(k)if i not in A)
    if anchors is None:
        opts=lambda S:(a for n in range(len(S)+1)for a in it.combinations(S,n))
        def testcut(U,V):
            return [[entry(U,a,V,b,())for b in idx([ds[i]for i in V])]for a in idx([ds[i]for i in U])]
        def entry(U,a,V,b,Ival):
            t=[0]*k
            for i,x in zip(U,a):t[i]=x
            for i,x in zip(V,b):t[i]=x
            for i,x in Ival:t[i]=x
            return T[tuple(t)]
        A0=next(a for a in opts(A)if rk(testcut(a,B),p)==r)
        B0=next(b for b in opts(B)if rk(testcut(A0,b),p)==r)
    else:
        A0,B0=anchors
        def entry(U,a,V,b,Ival):
            t=[0]*k
            for i,x in zip(U,a):t[i]=x
            for i,x in zip(V,b):t[i]=x
            for i,x in Ival:t[i]=x
            return T[tuple(t)]
    ck('anchor sizes',len(A0)<=r-1 and len(B0)<=r-1)
    AA=idx([ds[i]for i in A0]); BB=idx([ds[i]for i in B0]);I=tuple(i for i in range(k)if i not in A0+B0)
    X=[[entry(A0,a,B0,b,())for b in BB]for a in AA]
    ck('anchor rank',rk(X,p)==r)
    cp=rk(X,p,True);rp=rk(tr([[row[j]for j in cp]for row in X]),p,True)
    aa=[AA[i]for i in rp];bb=[BB[j]for j in cp]
    def mat(vals):return [[entry(A0,a,B0,b,vals)for b in bb]for a in aa]
    M=mat(());Mi=inv(M,p)
    Ns={i:[mm(Mi,mat(((i,j),)),p) for j in range(ds[i])]for i in I}
    for i in I:ck('actual anchor identity',Ns[i][0]==eye(r),r*r)
    for i,j in it.combinations(I,2):
        for x,y in it.product(Ns[i],Ns[j]):ck('cross commutation',mm(x,y,p)==mm(y,x,p),r*r)
    Us={a:[[entry(A0,a,B0,b,())for b in bb]]for a in AA}
    Vs={b:mm(Mi,[[entry(A0,a,B0,b,())]for a in aa],p)for b in BB}
    for z in idx([ds[i]for i in I]):
        iv=tuple(zip(I,z));Bnk=eye(r)
        for i,v in iv:Bnk=mm(Bnk,Ns[i][v],p)
        ck('actual normalized matrix product',mm(M,Bnk,p)==mat(iv),r*r)
        for a,b in it.product(AA,BB):ck('actual physical entry',mm(mm(Us[a],Bnk,p),Vs[b],p)[0][0]==entry(A0,a,B0,b,iv))
        for split in range(1<<len(I)):
            s=tuple(x for j,x in enumerate(iv)if split>>j&1);l=tuple(x for j,x in enumerate(iv)if not split>>j&1)
            ck('literal all-split Schur',mm(mm(mat(s),Mi,p),mat(l),p)==mat(iv),r*r)
    return r

def model_checks():
    for p in (2,101):
        for d,k in ((1,6),(2,6),(3,7)):
            ds=[2]*k;T={a:int(sum(a)==d)for a in idx(ds)}
            ck('Dicke expected cut',check_model(T,ds,p)==d+1)
        # Full anchor matrix; one exceptional site on a 3×3 block, commuting
        # scalar on it, and two free sites on a 2×2 nilpotent block.
        r=5;I=eye(r);P=zeros(r,r);Q=zeros(r,r);P[0][1]=1;Q[1][2]=1
        J=zeros(r,r);J[3][4]=1;D=zeros(r,r)
        for z in range(3):D[z][z]=1
        Ns=[[I,P,Q],[I,J],[I,D,J]];ds=[r,r,3,2,3]
        T={}
        for z in idx(ds[2:]):
            A=I
            for n,v in zip(Ns,z):A=mm(A,n[v],p)
            for a,b in it.product(range(r),repeat=2):T[(a,b)+z]=A[a][b]
        ck('noncommuting distinct core',mm(P,Q,p)!=mm(Q,P,p))
        ck('matrix bank max cut',check_model(T,ds,p,((0,),(1,)))==r)

def alternating_checks():
    for p in (2,3,101):
        for r in range(2,17):
            xi=[1]*r;eta=[i%2 for i in range(r)] if p==2 else [i%p for i in range(r)]
            # p=3 may wrap between pairs but adjacent entries always differ.
            xs=[]
            for i in range(0,r-1,2):
                A=zeros(r,r);B=zeros(r,r);A[i][i+1]=1;B[i+1][i]=1;xs += [A,B]
            def v(A):return sum(xi[i]*A[i][j]*eta[j]for i in range(r)for j in range(r))%p
            G=[[v(sub(mm(A,B,p),mm(B,A,p),p))for B in xs]for A in xs]
            ck('alternating block rank',rk(G,p)==len(xs))
            ck('rank cap',len(xs)<=2*r-2)
            for i in range(len(xs)):
                for j in range(len(xs)):
                    ck('actual cross blocks', (G[i][j]!=0)==(i//2==j//2 and i!=j))

def down(d,s):return [a for a in it.product(range(s+1),repeat=d)if sum(a)<=s]
def mpow(A,a,p):
    X=eye(len(A))
    for _ in range(a):X=mm(X,A,p)
    return X

def interp_checks():
    rng=random.Random(51092)
    for p in (101,1009):
        for n in (2,3,4,5):
            s=n-1;J=zeros(n,n)
            for i in range(n-1):J[i][i+1]=1
            d=min(3,s);Z=[mpow(J,i+1,p)for i in range(d)];A=down(d,s);H=len(A)
            ck('newton count',H==comb(d+s,s))
            Zbank=[]
            V=[]
            for a in A:
                Zp=eye(n)
                for Zi,v in zip(Z,a):Zp=mm(Zp,mpow(Zi,v,p),p)
                Zbank.append(Zp)
                V.append([prod(pow(y,b,p)for y,b in zip(a,beta))%p for beta in A])
            W=inv(V,p)
            for m in (1,2,n+1,n+5):
                # Actual linear free site evaluations; each row includes scalar and radical coefficients.
                coeff=[[rng.randrange(p)for _ in range(d+1)]for _ in range(m)]
                ck('commuting nilpotent basis',all(mm(x,y,p)==mm(y,x,p)for x,y in it.combinations(Z,2)))
                target=eye(n)
                for a in coeff:
                    M=sc(eye(n),a[0],p)
                    for z,v in zip(Z,a[1:]):M=add(M,sc(z,v,p),p)
                    target=mm(target,M,p)
                S=[zeros(n,n)for _ in range(s+m+1)]
                for j,y in enumerate(A):
                    f=[1]
                    for a in coeff:
                        bv=sum(u*v for u,v in zip(a[1:],y))%p
                        g=[0]*(len(f)+1)
                        for k,c in enumerate(f):g[k]=(g[k]+c*a[0])%p;g[k+1]=(g[k+1]+c*bv)%p
                        f=g
                    for i,alpha in enumerate(A):
                        b=W[i][j];g=s-sum(alpha)
                        if b:
                            for k,v in enumerate(f):S[g+k]=add(S[g+k],sc(Zbank[i],b*v,p),p)
                for i in range(s):ck('literal polynomial low coefficient zero',not any(entries(S[i])),n*n)
                ck('literal polynomial target coefficient',S[s]==target,n*n)
                # Confirm substitutions into actual polynomial at several nonzero t.
                for t in (1,2,7):
                    direct=zeros(n,n)
                    for j,y in enumerate(A):
                        cp=zeros(n,n)
                        for i,alpha in enumerate(A): cp=add(cp,sc(Zbank[i],pow(t,s-sum(alpha),p)*W[i][j],p),p)
                        f=prod((a[0]+t*sum(u*v for u,v in zip(a[1:],y)))%p for a in coeff)%p
                        direct=add(direct,sc(cp,f,p),p)
                    replay=zeros(n,n)
                    for i,mat in enumerate(S):replay=add(replay,sc(mat,pow(t,i,p),p),p)
                    ck('physical eval bank',direct==replay,n*n)

anchor_checks();model_checks();alternating_checks();interp_checks()
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'scope':'exact modular controls; proof is separate'},sort_keys=True,indent=2))
