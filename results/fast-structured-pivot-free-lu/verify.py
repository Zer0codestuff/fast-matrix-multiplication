from fractions import Fraction as F
import random,json
from itertools import product,combinations

def dot(a,b):return sum(u*v for u,v in zip(a,b))
def tr(A):return [list(z) for z in zip(*A)]
def mv(A,x):return [dot(r,x) for r in A]
def mm(A,B):return [[dot(a,b) for b in tr(B)] for a in A]
def add(A,B):return [[u+v for u,v in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):return [[u-v for u,v in zip(a,b)] for a,b in zip(A,B)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[v[i] if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def zeros(m,n):return [[F(0)]*n for _ in range(m)]
def block(A,B,C,D):return [a+b for a,b in zip(A,B)]+[a+b for a,b in zip(C,D)]
def inv(A):
    n=len(A)
    T=[list(map(F,r))+e for r,e in zip(A,eye(n))]
    for i in range(n):
        k=next((k for k in range(i,n) if T[k][i]),None)
        if k is None:return None
        T[i],T[k]=T[k],T[i]
        p=T[i][i];T[i]=[x/p for x in T[i]]
        for k in range(n):
            if k!=i:
                p=T[k][i];T[k]=[u-p*v for u,v in zip(T[k],T[i])]
    return [r[n:] for r in T]
def lu(A):
    n=len(A);L=eye(n);U=[list(map(F,r)) for r in A]
    for k in range(n):
        if not U[k][k]:return None
        for i in range(k+1,n):
            x=U[i][k]/U[k][k];L[i][k]=x
            U[i]=[a-x*b for a,b in zip(U[i],U[k])]
    assert mm(L,U)==A
    return L,U
def walsh_index(i,j):return F(-1 if (i&j).bit_count()%2 else 1)
def fwht(x):
    y=list(x);step=1
    while step<len(y):
        for i in range(0,len(y),2*step):
            for j in range(step):
                a,b=y[i+j],y[i+j+step]
                y[i+j]=a+b;y[i+j+step]=a-b
        step*=2
    return y
rng=random.Random(550219)
ct={'walsh_exact':0,'sparse_duplicate_taps':0,'frame_energy_fixture':0,'frame_significant_fixture':0,'discrete_smallball_counts':0,'negative_second_moment':0,'shared_L':0,'prefix_interpolation':0,'perturbation_literal':0,'block_residual_embedding':0}
# Nontrivial frame, exact Plancherel and actual significant support for rational directions.
N=32;n=4;J=[0,5,7,23];V=[[walsh_index(i,j) for j in J] for i in range(N)]
assert mm(tr(V),V)==diag([F(N)]*n)
for I in combinations(range(N),3):
    # Frobenius squared upper bound on restriction: 3*n <= 3*n.
    T=[V[i] for i in I]
    assert sum(dot(x,x) for x in T)<=3*n
    ct['frame_energy_fixture']+=1
for z in [r for r in eye(4)]+[[F(e,2) for e in s] for s in product([-1,1],repeat=4)]+[[F(3,5),F(4,5),F(0),F(0)],[F(0),F(3,5),F(0),F(4,5)]]:
    w=mv(V,z);pad=[F(0)]*N
    for j,x in zip(J,z):pad[j]=x
    assert fwht(pad)==w
    assert dot(w,w)==N*dot(z,z)
    assert sum(abs(x)>=F(1,2) for x in w)>=3
    ct['walsh_exact']+=1;ct['frame_significant_fixture']+=1
# Exact interval count (affine coefficient absolute >=1/2, step 2/L).
for L0 in (8,16,32,64):
    t=F(1,L0);vals=[F(2*h-(L0-1),L0) for h in range(L0)]
    for coef in (F(1,2),F(-1,2),F(2,3),F(-9,7),F(3)):
        for off in [F(i,17) for i in range(-9,10)]:
            for c0 in [F(j,11) for j in range(-8,9)]:
                hits=sum(abs(coef*z+off-c0)<=t for z in vals)
                assert hits<=3
                ct['discrete_smallball_counts']+=1
# Sparse tap construction actual rational; Q made by exact rational Givens.
for n in range(2,9):
    N=1<<(4*n-1).bit_length()
    for trial in range(8):
        J=rng.sample(range(N),n);V=[[walsh_index(i,j) for j in J] for i in range(N)]
        taps=[]
        for i in range(n):
            ids=[rng.randrange(N) for _ in range(7)];ids[1]=ids[0]
            vals=[F(2*rng.randrange(32)-31,32) for _ in ids];taps.append(list(zip(ids,vals)))
        R=zeros(n,N)
        for i,rs in enumerate(taps):
            for j,v in rs:R[i][j]+=v
        M=mm(R,V)
        z=[F(rng.randrange(-7,8),8) for _ in range(n)];pad=[F(0)]*N
        for j,x in zip(J,z):pad[j]=x
        w=fwht(pad)
        assert w==mv(V,z)
        assert [sum(a*w[j] for j,a in rs) for rs in taps]==mv(M,z)
        ct['walsh_exact']+=1;ct['sparse_duplicate_taps']+=n
        Q=eye(n)
        for k in range(n-1):
            rot=eye(n);rot[k][k]=rot[k+1][k+1]=F(3,5);rot[k][k+1]=F(-4,5);rot[k+1][k]=F(4,5)
            Q=mm(Q,rot)
        assert mm(tr(Q),Q)==eye(n)
        G=mm(M,Q);gu=lu(G)
        if gu is None:continue
        L,U=gu
        R0=[[F(0) if j<i else F(1,2**(3*i)) if j==i else F(rng.randrange(-3,4),7) for j in range(n)] for i in range(n)]
        Y=mm(G,R0);ylu=lu(Y)
        assert ylu is not None and ylu[0]==L and ylu[1]==mm(U,R0)
        ct['shared_L']+=1
        for k in range(1,n+1):
            X=[r[:k] for r in G[:k]];XI=inv(X);assert XI is not None
            if k>=2:
                for i in range(k):
                    rest=[X[j] for j in range(k) if j!=i]
                    y=mv(rest,X[i]);g=mm(rest,tr(rest));Gi=inv(g);assert Gi is not None
                    dist2=dot(X[i],X[i])-dot(y,mv(Gi,y))
                    col=tr(XI)[i]
                    assert dist2>0 and dist2*dot(col,col)==1
                    ct['negative_second_moment']+=1
            if k<n:
                GT=[r[:k] for r in G[k:]];YT=[r[:k] for r in Y[k:]]
                YI=inv([r[:k] for r in Y[:k]]);assert YI is not None
                W=mm(GT,XI);assert W==mm(YT,YI)
                assert all(W[i][k-1]==L[k+i][k-1] for i in range(n-k))
                ct['prefix_interpolation']+=1
        # Perturbation identity G'R=Y+F, not assuming exact pivot safety from fixture.
        E=[[F(rng.randrange(-2,3),2**(20+n)) for _ in range(n)] for _ in range(n)]
        Rinv=inv(R0);Gp=add(G,mm(E,Rinv));Yp=add(Y,E)
        assert mm(Gp,R0)==Yp
        ct['perturbation_literal']+=n*n

# Perturbation ledger in a recursive trailing interval, original entries unchanged except embedded residual.
for b in range(1,5):
    for c in range(1,5):
        a=2; p=b+c
        L0=eye(a);L0[1][0]=F(-3,7)
        Ltail=[[F(rng.randrange(-4,5),8) for _ in range(a)] for _ in range(p)]
        U0=[[F(1),F(2,7)],[F(0),F(3,2)]]
        Utail=[[F(rng.randrange(-4,5),8) for _ in range(p)] for _ in range(a)]
        S11=diag([F(j+2,3) for j in range(b)])
        S12=[[F(rng.randrange(-5,6),8) for _ in range(c)] for _ in range(b)]
        S21=[[F(rng.randrange(-5,6),8) for _ in range(b)] for _ in range(c)]
        S22=[[F(rng.randrange(-5,6),8) for _ in range(c)] for _ in range(c)]
        Schur=block(S11,S12,S21,S22)
        Lprev=block(L0,zeros(a,p),Ltail,eye(p))
        original=mm(Lprev,block(U0,Utail,zeros(p,a),Schur))
        E11=[[F(rng.randrange(-3,4),1024) for _ in range(b)] for _ in range(b)]
        E12=[[F(rng.randrange(-3,4),1024) for _ in range(c)] for _ in range(b)]
        E21=[[F(rng.randrange(-3,4),1024) for _ in range(b)] for _ in range(c)]
        E22=[[F(rng.randrange(-3,4),1024) for _ in range(c)] for _ in range(c)]
        left=lu(add(S11,E11));assert left
        L11,U11=left
        U12=mm(inv(L11),add(S12,E12));L21=mm(add(S21,E21),inv(U11))
        T=sub(add(S22,E22),mm(L21,U12))
        corrected_active=mm(block(L11,zeros(b,c),L21,eye(c)),block(U11,U12,zeros(c,b),T))
        E=block(E11,E12,E21,E22)
        assert corrected_active==add(Schur,E)
        corrected_original=mm(Lprev,block(U0,Utail,zeros(p,a),corrected_active))
        assert corrected_original==add(original,block(zeros(a,a),zeros(a,p),zeros(p,a),E))
        ct['block_residual_embedding']+= (a+p)**2
assert ct['shared_L']>30
print(json.dumps(ct,sort_keys=True,indent=2))
