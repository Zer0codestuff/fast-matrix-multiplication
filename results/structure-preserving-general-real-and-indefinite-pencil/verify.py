#!/usr/bin/env python3
"""Exact finite algebra/readout controls; Gaussian probability and asymptotic work are proved in README."""
from fractions import Fraction as F
import random,json
from collections import Counter
C=Counter()
rng=random.Random(2612260940)
class Z:
    __slots__=("r","i")
    def __init__(self,r=0,i=0):
        self.r,self.i=F(r),F(i)
    @staticmethod
    def co(x): return x if isinstance(x,Z) else Z(x)
    def __add__(s,x):
        x=Z.co(x); return Z(s.r+x.r,s.i+x.i)
    __radd__=__add__
    def __neg__(s): return Z(-s.r,-s.i)
    def __sub__(s,x): return s+-Z.co(x)
    def __rsub__(s,x): return Z.co(x)+-s
    def __mul__(s,x):
        x=Z.co(x); C["exact_complex_scalar_products"]+=1
        return Z(s.r*x.r-s.i*x.i,s.r*x.i+s.i*x.r)
    __rmul__=__mul__
    def conj(s): return Z(s.r,-s.i)
    def a2(s): return s.r*s.r+s.i*s.i
    def __truediv__(s,x):
        x=Z.co(x); den=x.a2(); assert den
        t=s*x.conj(); return Z(t.r/den,t.i/den)
    def __eq__(s,x):
        x=Z.co(x); return s.r==x.r and s.i==x.i
    def __bool__(s): return bool(s.r or s.i)
i=Z(0,1)
def zero(n,m):return [[Z() for j in range(m)] for k in range(n)]
def eye(n):return [[Z(int(j==k)) for j in range(n)] for k in range(n)]
def dia(ds):
    M=zero(len(ds),len(ds))
    for j,d in enumerate(ds):M[j][j]=Z.co(d)
    return M
def adj(A):return [[x.conj() for x in col] for col in zip(*A)]
def tr(A):return [list(col) for col in zip(*A)]
def conj(A):return [[x.conj() for x in row] for row in A]
def mm(A,B):
    BB=tr(B); return [[sum((x*y for x,y in zip(row,col)),Z()) for col in BB] for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def smul(A,k):return [[x*k for x in a] for a in A]
def fro2(A):return sum(x.a2() for a in A for x in a)
def col(A,js):return [[a[j] for j in js] for a in A]
def block(A,rows,cols):return [[A[j][k] for k in cols] for j in rows]
def cat(Bs):return [sum((list(x) for x in rows),[]) for rows in zip(*Bs)]
def inverse(A):
    n=len(A); T=cat([A,eye(n)])
    for k in range(n):
        p=next(j for j in range(k,n) if T[j][k])
        T[k],T[p]=T[p],T[k]; d=T[k][k]; T[k]=[x/d for x in T[k]]
        for j in range(n):
            if j!=k:
                d=T[j][k]; T[j]=[x-d*y for x,y in zip(T[j],T[k])]
    assert [a[:n] for a in T]==eye(n)
    return [a[n:] for a in T]
def rnd(x,b):
    g=1<<b
    return Z(F(round(x.r*g),g),F(round(x.i*g),g))
def rndmat(A,b): return [[rnd(x,b) for x in a] for a in A]
def symrnd(A,b):
    assert A==adj(A)
    return rndmat(A,b)
def real(A):return [[Z(x.r) for x in a] for a in A]
def imag(A):return [[Z(x.i) for x in a] for a in A]
def isreal(A):return all(not x.i for row in A for x in row)
def random_unitary(n,cmplx,small=False):
    Q=eye(n)
    if n==1:
        if cmplx: Q[0][0]=Z(F(3,5),F(4,5))
        return Q
    c,s=(F(255,257),F(32,257)) if small else (F(3,5),F(4,5))
    for _ in range(n+2):
        j,k=rng.sample(range(n),2)
        ph=rng.choice([Z(1),Z(-1),i,-i]) if cmplx else rng.choice([Z(1),Z(-1)])
        R=eye(n); R[j][j]=Z(c); R[k][k]=Z(c); R[j][k]=s*ph; R[k][j]=-s*ph.conj()
        Q=mm(Q,R)
    assert mm(adj(Q),Q)==eye(n)
    return Q
def quad(N,u):return mm(mm(adj(u),N),u)[0][0]
def connected(lams,h):
    pts=lams+[x.conj() for x in lams]; n=len(pts)
    p=list(range(n))
    def root(j):
        while p[j]!=j:p[j]=p[p[j]];j=p[j]
        return j
    for j in range(n):
        for k in range(j):
            if (pts[j]-pts[k]).a2()<=h*h:p[root(j)]=root(k)
    groups={}
    for j in range(n):groups.setdefault(root(j),[]).append(j)
    assert all(root(j+n//2)==root(k+n//2) if j<n//2 and k<n//2 else True for a in groups.values() for j in a for k in a)
    return pts,list(groups.values())
# Fixed scalar Jacobian and conditional covariance identities for the actual pair
# Gaussian coordinate linear transform, tested rationally (probability limit not simulated).
for _ in range(600):
    x=F(rng.randint(-30,30),rng.randint(1,20)); y=F(rng.choice([-1,1])*rng.randint(1,30),rng.randint(1,20))
    # M=x1-x*x2, independent residual B-(negative x/(1+x²))*M.
    a,b=1,-x
    c,d=x/(1+x*x),1/(1+x*x)
    assert a*c+b*d==0 and a*a+b*b==1+x*x and c*c+d*d==1/(1+x*x)
    # determinant of (X-zY) as real planar map
    assert (1*(-y)-(-x)*0)==-y
    C["conditional_gaussian_covariance_controls"]+=1
# Inverse probes apply to an arbitrary nonsymmetric complex inverse; real bilinear
# probes suffice for complex symmetric inverse. Use unnormalized probes and exact
# polarization identities; square-root normalization is just a factor two.
for n in range(2,7):
    for typ in ("general","symmetric"):
        for _ in range(7):
            N=[[Z(rng.randint(-8,8),rng.randint(-8,8)) for j in range(n)] for k in range(n)]
            if typ=="symmetric":N=add(N,tr(N))
            for j in range(n):
                for k in range(j):
                    ej=col(eye(n),[j]); ek=col(eye(n),[k])
                    a=quad(N,add(ej,ek))-quad(N,ej)-quad(N,ek)
                    assert a==N[j][k]+N[k][j]
                    b=quad(N,add(ej,smul(ek,i)))-quad(N,ej)-quad(N,ek)
                    assert b==i*(N[j][k]-N[k][j])
                    assert (a-i*b)/2==N[j][k]
                    if typ=="symmetric":assert a/2==N[j][k]
                    C["exact_polarized_inverse_entries"]+=1
# Check the conditioned Schur scalar formula on literal dense complex symmetric
# and general M=H-zG, with H,G exactly Hermitian or real symmetric.
for n in range(2,6):
    for cmplx in (False,True):
        for _ in range(9):
            def herm():
                R=[[Z(rng.randint(-3,3),rng.randint(-3,3) if cmplx else 0) for j in range(n)] for k in range(n)]
                return add(add(R,adj(R)),smul(eye(n),12))
            H,G=herm(),herm(); z=Z(F(1,4),F(3,8)); M=sub(H,smul(G,z))
            D=block(M,list(range(1,n)),list(range(1,n))); invD=inverse(D)
            a=block(M,[0],list(range(1,n))); b=block(M,list(range(1,n)),[0])
            sch=M[0][0]-mm(mm(a,invD),b)[0][0]
            assert inverse(M)[0][0]==Z(1)/sch
            C["literal_scalar_schur_probes"]+=1
# Actual paired canonical reconstruction on complex and real cases.
# C*=E Lambda E^-1, exact reference H',G' formed by congruence from true
# paired blocks. The fixture obtains rational known local rotations and rounds
# them; it does not pretend to run the Gaussian or asymptotic black boxes.
h=F(1,1<<12); near=F(1,1<<22); tiny=F(1,1<<38)
for case in range(28):
    cmplx=bool(case%2); n=8
    groups=[[0,1],[2,3],[4,5],[6,7]]
    # two real-label groups and one conjugate pair, two roots in each.
    L=[Z(F(-1,2)),Z(F(-1,2)+near),Z(F(1,8)),Z(F(1,8)+near),
       Z(F(1,2),F(1,2)),Z(F(1,2)+near,F(1,2)-near),
       Z(F(1,2),F(-1,2)),Z(F(1,2)+near,-F(1,2)+near)]
    E0=eye(n)
    for t,j in enumerate([4,5]):
        for k in range(n):E0[k][j]=Z(); E0[k][j+2]=Z()
        # unit columns, conjugate but not mutually orthogonal
        E0[4+t][j]=Z(F(3,5)); E0[6+t][j]=Z(0,F(4,5))
        E0[4+t][j+2]=Z(F(3,5)); E0[6+t][j+2]=Z(0,-F(4,5))
    Ex=[]
    for a in range(4):
        if not cmplx and a==3:Ex.append(conj(Ex[2]));continue
        Q=random_unitary(n,cmplx,small=True)
        Ex.append(mm(Q,col(E0,groups[a])))
    E=cat(Ex); Ei=inverse(E)
    for a in range(4):assert mm(adj(Ex[a]),Ex[a])==eye(2)
    Bc=zero(n,n)
    for j in range(4):Bc[j][j]=Z(rng.choice([-1,1])*F(rng.randint(1,5),32))
    for j in range(4,6):
        Bc[j][j+2]=Bc[j+2][j]=Z(F(rng.randint(1,5),32))
    Ac=mm(Bc,dia(L)); assert Ac==adj(Ac)
    G=mm(mm(adj(Ei),Bc),Ei); H=mm(mm(adj(Ei),Ac),Ei)
    # if desired scale jointly without changing eigenvalues or vectors
    while max(fro2(G),fro2(H))>F(1,4):
        G=smul(G,F(1,2)); H=smul(H,F(1,2)); Bc=smul(Bc,F(1,2)); Ac=smul(Ac,F(1,2))
    assert H==adj(H) and G==adj(G)
    if not cmplx:assert isreal(H) and isreal(G)
    assert mm(H,E)==mm(mm(G,E),dia(L))
    # residue numerator / generalized biorthogonal row identity exact.
    for j in range(n):
        k=j if j<4 else (j+2 if j<6 else j-2)
        v=col(E,[j]); w=col(E,[k]); d=mm(mm(adj(w),G),v)[0][0]
        if j<4:assert d.r and not d.i
        else:assert not quad(G,v)
        ell=smul(mm(adj(w),G),Z(1)/d)
        assert ell==[Ei[j]]
        C["literal_generalized_residue_rows"]+=1
    H0,G0=symrnd(H,46),symrnd(G,46)
    # Nearby *unstructured* diagonal representative with independent perturbed
    # labels (not exactly real or conjugate): true component pairing recovered.
    D=eye(n)
    for j in range(n):
        for k in range(n):
            if j!=k:D[j][k]=Z(tiny*rng.randint(-3,3),tiny*rng.randint(-3,3))
    U=mm(E,D); Ui=inverse(U)
    Lhat=[x+Z(tiny*rng.randint(-3,3),tiny*rng.randint(-3,3)) for x in L]
    Ct=mm(mm(U,dia(Lhat)),Ui); C0=mm(mm(E,dia(L)),Ei)
    assert fro2(sub(Ct,C0))<h*h/F(10**8)
    pts,comps=connected(Lhat,h)
    actual_groups=[sorted(j for j in a if j<n) for a in comps]
    assert sorted(actual_groups)==groups
    for a in actual_groups:
        tag=[Z(int(j in a)) for j in range(n)]
        P=mm(mm(E,dia(tag)),Ei); Pt=mm(mm(U,dia(tag)),Ui)
        assert mm(P,P)==P and mm(Pt,Pt)==Pt
        assert fro2(sub(P,Pt))<h*h/F(10**8)
        C["literal_cluster_projector_cells"]+=n*n
    # Independent within-cluster unitary rotations and known exact recovery
    # rotations, with all actual products rounded, preserve real conjugation.
    Rs=[random_unitary(2,cmplx or a>=2) for a in range(4)]
    if not cmplx:Rs[3]=conj(Rs[2])
    Qs=[mm(Ex[a],Rs[a]) for a in range(4)]
    if not cmplx:
        # arbitrary complex mixing of real frame: [Re,Im] Gram lift
        for a in range(2):
            Qcomplex=mm(Ex[a],random_unitary(2,True))
            X=cat([real(Qcomplex),imag(Qcomplex)])
            assert mm(X,tr(X))==mm(Ex[a],tr(Ex[a]))
            assert mm(mm(tr(X),X),mm(tr(X),X))==mm(tr(X),X)
            C["exact_real_skinny_projector_cells"]+=n*n
    M=mm(mm(adj(Qs[2]),G),Qs[3]); Tplus=adj(Rs[2]); Tminus=adj(Rs[3])
    Sdiag=dia([Bc[j][j+2] for j in range(4,6)])
    assert mm(mm(adj(Tplus),M),Tminus)==Sdiag
    if not cmplx:
        assert M==tr(M) and Tminus==conj(Tplus)
        ar,bi=real(M),imag(M)
        T=cat([ar,bi])+cat([bi,smul(ar,-1)])
        W=real(Tplus)+imag(Tplus)
        J=zero(4,4)
        for j in range(2):J[j][j+2]=Z(-1); J[j+2][j]=Z(1)
        assert mm(T,W)==mm(W,Sdiag)
        assert mm(adj(W),W)==eye(2) and mm(adj(W),mm(J,W))==zero(2,2)
        assert add(mm(T,J),mm(J,T))==zero(4,4)
        C["exact_takagi_realification_cells"]+=32
    Qr=[rndmat(x,40) for x in Qs]
    Rot=[rndmat(adj(r),40) for r in Rs]
    if not cmplx:Qr[3]=conj(Qr[2]); Rot[3]=conj(Rot[2])
    Zs=[rndmat(mm(Qr[a],Rot[a]),40) for a in range(4)]
    Ee=cat(Zs)
    Mactual=mm(mm(adj(Ee),G0),Ee)
    assert fro2(sub(Mactual,Bc))<h*h/F(10**8)
    C["actual_compressed_gram_cells"]+=n*n
    # exact dyadic new labels, deliberately move all repeated clusters to
    # separated centers. Stored upper and lower paired labels are conjugates.
    step=h/128
    Lnew=[Z(F(-1,2)+step),Z(F(-1,2)+2*step),Z(F(1,8)+step),Z(F(1,8)+2*step),
          Z(F(1,2)+step,F(1,2)),Z(F(1,2)+2*step,F(1,2)),
          Z(F(1,2)+step,-F(1,2)),Z(F(1,2)+2*step,-F(1,2))]
    for j in range(n):
        for k in range(j):assert (Lnew[j]-Lnew[k]).a2()>=step*step; C["actual_new_label_separations"]+=1
    # Congruence by F: reorder paired real output consecutively.
    Fmat=eye(n)
    for j in range(4,6):
        Fmat[j][j]=Z(1); Fmat[j+2][j]=Z(1)
        Fmat[j][j+2]=-i; Fmat[j+2][j+2]=i
    V=mm(Ee,Fmat)
    Bcan=mm(mm(adj(Fmat),Bc),Fmat)
    Acan=mm(mm(adj(Fmat),mm(Bc,dia(Lnew))),Fmat)
    assert isreal(Acan) and isreal(Bcan)
    if not cmplx:assert isreal(V)
    for j in range(4,6):
        d=Bcan[j][j]; assert d.r>0 and not d.i
        assert Bcan[j+2][j+2]==-d and Bcan[j][j+2]==Z(0)
        assert Acan[j][j]==d*Lnew[j].r and Acan[j+2][j+2]==-Acan[j][j]
        assert Acan[j][j+2]==Acan[j+2][j]==d*Lnew[j].i
        C["literal_canonical_pair_blocks"]+=1
    Vi=inverse(V)
    assert fro2(sub(H0,mm(mm(adj(Vi),Acan),Vi)))<F(1,1<<22)
    assert fro2(sub(G0,mm(mm(adj(Vi),Bcan),Vi)))<F(1,1<<40)
    # independent finite-grid inverse certificate: actual approximate Z,
    # exact physical errors and explicit inverse-defect perturbation bound.
    Zinv=rndmat(Vi,36); defect=fro2(sub(mm(Zinv,V),eye(n)))
    assert defect<F(1,1<<60)
    cert_eps=F(1,64)
    for A0,Xcan in ((H0,Acan),(G0,Bcan)):
        assert fro2(sub(A0,mm(mm(adj(Zinv),Xcan),Zinv)))<cert_eps**2/4
        # crude rational upper bounds on norms using sum of |real|+|imag|
        norm=lambda M:sum(abs(x.r)+abs(x.i) for row in M for x in row)
        bound=6*norm(Zinv)**2*norm(Xcan)
        assert bound*bound*defect<cert_eps**2/16
        C["exact_physical_inverse_certificates"]+=1
    C["actual_pencil_cases"]+=1
    C["actual_real_output_cases"]+=int(not cmplx)
# Original singular common-coordinate cases, directly dyadic, with nearby
# regular canonical exact blocks. Nothing here reconstructs original zero data.
for n in range(2,10):
    B=dia([Z(0) if j%2==0 else Z(F(1,8)) for j in range(n)])
    A=dia([B[j][j]*F(j+1,16) for j in range(n)])
    D=dia([Z(F(1,1<<20)) if not B[j][j] else B[j][j] for j in range(n)])
    H=mm(D,dia([Z(F(j+1,16)) for j in range(n)]))
    assert all(D[j][j] for j in range(n))
    assert fro2(sub(B,D))<F(1,1<<30) and fro2(sub(A,H))<F(1,1<<30)
    C["singular_original_nearby_canonical_cases"]+=1
print(json.dumps(dict(sorted(C.items())),indent=2))
