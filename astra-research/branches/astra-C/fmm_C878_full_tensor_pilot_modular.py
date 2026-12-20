"""Exact modular replay of the C877 algebraic Gram candidate and full cyclic linear equations."""
from fractions import Fraction as Q
import itertools, json
from sympy import primerange

N=7
def field_setup(p):
    def iv(a): return pow(int(a)%p,-1,p)
    def q(a):
        if isinstance(a,Q): return (a.numerator*iv(a.denominator))%p
        return int(a)%p
    def add(a,b): return [(x+y)%p for x,y in zip(a,b)]
    def sc(a,b): return [(a*x)%p for x in b]
    def lin(*values): return [sum(c*v[i] for c,v in values)%p for i in range(len(values[0][1]))]
    def tr(M): return list(map(list,zip(*M)))
    def d(a,b): return sum(x*y for x,y in zip(a,b))%p
    def mv(M,a): return [d(row,a) for row in M]
    def mm(A,B): return [[d(row,col) for col in tr(B)] for row in A]
    def inv2(M):
        a,b=M[0];c,e=M[1];t=iv(a*e-b*c)
        return [[a0*t%p for a0 in row] for row in [[e,-b],[-c,a]]]
    def rref_rows(M):
        A=[[x%p for x in row] for row in M]
        piv=[]; ii=0
        for j in range(len(A[0])):
            k=next((k for k in range(ii,len(A)) if A[k][j]),None)
            if k is None: continue
            A[k],A[ii]=A[ii],A[k]
            A[ii]=sc(iv(A[ii][j]),A[ii])
            for k in range(len(A)):
                if k!=ii and A[k][j]: A[k]=lin((1,A[k]),(-A[k][j],A[ii]))
            piv.append(j);ii+=1
            if ii==len(A): break
        return piv,A[:ii]
    def rt(a):
        return next((x for x in range(1,p) if x*x%p==a%p),None)
    return iv,q,lin,tr,d,mv,mm,inv2,rref_rows,rt

def mat(e):
    R,x,y=e[:3],e[3:5],e[5:]
    return [[R[0],R[1],x[0]],[R[2],-R[0],x[1]],[y[0],y[1],0]]

def go(p):
    iv,q,lin,tr,d,mv,mm,inv2,rref_rows,rt=field_setup(p)
    s77,s231=rt(77),rt(231)
    if not s77 or not s231 or p in (2,3,5,7): return
    rho=(38+3*s231)*iv(252)%p
    if not rho: return
    sV=rt(iv(6*rho))
    if not sV: return
    G=[[2,0,0],[0,0,1],[0,1,0]]
    dd=q(Q(-7,2)); P=q(Q(126,5))
    kR=[0,-3,1]
    lR=[q(Q(3,5))*s77%p,-q(Q(48,5)),q(Q(16,5))]
    vR=[0,3*sV,sV]
    kl=[kR,lR]
    gkl=d(kR,mv(G,lR))
    assert gkl==q(Q(-96,5))
    assert d(vR,mv(G,vR))==iv(rho)
    assert d(kR,mv(G,vR))==d(lR,mv(G,vR))==0
    I=[[-6,gkl],[gkl,-6]]
    B0=q(Q(-7,12))
    # C877 values at n=m=-2: (nu²+3)/(12(nu+1))=-7/12.
    c=s231*iv(252)%p
    e=-c%p
    rks=[(-2-6*B0-6*c)%p,(-2-6*B0+6*c)%p]
    sks=[(-2-6*B0-6*e)%p,(-2-6*B0+6*e)%p]
    def lift(cross):
        t=mv(inv2(I),cross)
        return lin((t[0],kR),(t[1],lR),(rho,vR))
    r,s=lift(rks),lift(sks)
    assert d(r,mv(G,r))==d(s,mv(G,s))==(-2+3*s231)*iv(252)%p
    assert d(r,mv(G,s))==(-4+s231)*iv(84)%p
    vk=mv(G,vR)+[0,iv(rho*(1-iv(dd))),0,-1]
    hk=mv(G,kR)+[0,0,1,0]
    hl=mv(G,lR)+[P,0,0,0]
    U=lin((-iv(12),hk),(-iv(12),hl),(-iv(3),vk))
    T=lin((-iv(12),hk),(iv(12),hl))
    assert [d(U,r+[0]*4),d(T,r+[0]*4)]==[B0,c]
    assert [d(U,s+[0]*4),d(T,s+[0]*4)]==[B0,e]
    a=[(2*B0-6*e)%p,(6*B0+6*e)%p]
    b=[(2*B0+6*c)%p,(-6*B0+6*c)%p]
    fr=(-2*(c+(B0+iv(2))*iv(3)))%p
    gs=(-2*(-e+(B0+iv(2))*iv(3)))%p
    f=lin((a[0],U),(a[1],T),(-iv(2)-gs,vk),(1,mv(G,s)+[0]*4))
    g=lin((b[0],U),(b[1],T),(-iv(2)-fr,vk),(1,mv(G,r)+[0]*4))
    UA=[U,T,vk,f]; UB=[U,T,vk,g]
    assert len(rref_rows(UA+[g])[0])==5
    Bmat=[[0]*N for _ in range(N)]
    Biv=[[0]*N for _ in range(N)]
    for i,j in itertools.product(range(3),repeat=2): Bmat[i][j]=G[i][j];Biv[i][j]=G[i][j] if i!=0 else q(Q(1,2)) if j==0 else 0
    for i in range(2):
        Bmat[i+3][i+5]=1;Bmat[i+5][i+3]=-dd
        Biv[i+3][i+5]=-iv(dd);Biv[i+5][i+3]=1
    C=[[-2,6,0,0],[-6,-6,0,0],[0,0,iv(2),1],[0,0,1,0]]
    Ci=[[-iv(8),-iv(8),0,0],[iv(8),-iv(24),0,0],[0,0,0,1],[0,0,1,-iv(2)]]
    assert mm(mm(UB,Biv),tr(UA))==[[x%p for x in row] for row in Ci]
    H=mm(mm(tr(UA),C),UB)
    S=[[ (Bmat[i][j]-H[i][j])%p for j in range(N)] for i in range(N)]
    _,bs=rref_rows(S); _,as_=rref_rows(tr(S))
    assert len(bs)==len(as_)==3
    units=[[int(i==j) for j in range(N)] for i in range(N)]
    k=kR+[1,0,0,0];l=lR+[0,0,P,0]
    L0=lin((2,U),(-iv(2),vk));L1=lin((-1,U),(-3,T),(-iv(2),vk));L2=lin((-1,U),(3,T),(-iv(2),vk))
    triples=list(itertools.product(range(N),repeat=3))
    def cyc(a,b,c,idx):
        i,j,h=idx
        return (a[i]*b[j]*c[h]+a[j]*b[h]*c[i]+a[h]*b[i]*c[j])%p
    raw=[(2*iv(3)*cyc(L0,L2,L1,idx)+cyc(f,vk,g,idx))%p for idx in triples]
    ms=[mat(v) for v in units]
    phys=[sum(mm(mm(ms[i],ms[j]),ms[k])[h][h] for h in range(3))%p for i,j,k in triples]
    rem=lin((1,phys),(-1,raw))
    Atoms=[(a,b,z) for a,b,z in itertools.product(as_,bs,units)]
    Atoms += [(units[5+i],units[3+i],z) for i in range(2) for z in units]
    cols=[[cyc(a,b,z,idx) for idx in triples] for a,b,z in Atoms]
    rp,_=rref_rows(tr(cols))
    ra,_=rref_rows(tr(cols+[rem]))
    out=dict(p=p,rk=len(rp),aug_rank=len(ra),atom_count=len(Atoms),s77=s77,s231=s231,sV=sV)
    if len(ra)==len(Atoms)+1:
        allcols=cols+[rem]
        px,_=rref_rows(allcols)
        assert len(px)==len(allcols)
        minor=[[v[j]%p for j in px] for v in allcols]
        det=1
        for j in range(len(minor)):
            i=next(i for i in range(j,len(minor)) if minor[i][j])
            if i!=j:
                minor[i],minor[j]=minor[j],minor[i]
                det=-det
            z=minor[j][j]
            det=det*z%p
            for i in range(j+1,len(minor)):
                ratio=minor[i][j]*iv(z)%p
                for jj in range(j,len(minor)): minor[i][jj]=(minor[i][jj]-ratio*minor[j][jj])%p
        assert det%p
        out.update(minor_det=det%p, equation_indices=px)
    return out

if __name__=="__main__":
    for p in primerange(11,800):
        ans=go(p)
        if ans:
            print(json.dumps(ans),flush=True)
            if ans["aug_rank"]==ans["atom_count"]+1: break
