"""One E35 defect: jointly nest A, B and C cohort freedoms."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import factor,Echelon
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def run(name,wa,wb,wc,s,wb_small=None,sparse=False):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;X=2*d;n=X+1;assert S==(X,n,n) and 0<=wb<=n and 0<=wc<=X and wb+wc>0 and 1<=s<=d and wb>=1 and 1<=wa<=X and wc>=1
    wb_small=wb if wb_small is None else wb_small;assert 1<=wb_small<=wb
    Tags=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    K=[defaultdict(list),defaultdict(list)];long=((X,1),);T=set()
    for i,(tag,ij,slot)in enumerate(Tags):
        if tag!='column' or slot not in (1,2,4,5):continue
        leg=1 if slot in (2,5)else 2
        if not ((slot==1 and ij[0]<d)or (slot==2) or(slot==4)or(slot==5 and ij[0]!=0)):continue
        u,v=factor(U[i][1][leg],S[(leg+1)%3]);assert u==long
        K[leg-1][v].append(i);T.add((slot,ij[0]))
    assert len(T)==2*n
    assert all(len(V)==n and all(len(G)==d for G in V.values())for V in K)
    R0,R2=K[1],K[0]
    E0=Echelon();rank0=sum(E0.add(u)for u in R0);E2=Echelon();rank2=sum(E2.add(u)for u in R2)
    assert rank0==X and rank2==n
    # Short axis choose w_C independent cohort columns; if all X columns
    # absent the unique additional dependent direction is dropped too.
    def key(q):return (len(q),q)
    L=d-1;JA=tuple(range(X-wa,X));JC=tuple(range(X-wc,X))
    al=[((i,1),(L,1))if i<L else ((L,1),)for i in range(d)]
    lower=[((d+i,1),)for i in range(d)]
    if sparse:
        assert wa==wc==d
        G0,Z0,dG0=basis(X,JC,tuple(((i,1),)for i in range(d)))
    else:G0,Z0,dG0=basis(X,tuple(reversed(range(X))),al+lower)
    H0=Echelon()
    for v in (al+lower)[:wc]:H0.add(v)
    d0=[i for v,I in R0.items()if not H0.reduce(v)for i in I]
    assert len(d0)>=d*(wc+int(wc==X))
    Aidx={(k,tuple(v),l):i for i,(k,v,l)in enumerate(Tags)}
    star=L if sparse else 0
    Akeys=[('edge',(i,star),s)for i in range(d)if i!=star for s in (6,9)]+[('vert',(star,),1),('vert',(star,),3),('boundary',(star,),27)]
    Aq=((L,1),(X,1))if sparse else((0,1),(L,1),(X,1));Ra=[]
    for z in Akeys:
        i=Aidx[z];u,v=factor(U[i][1][0],n);assert v==Aq
        X0=dict(u)
        W0={i:sum(G0[j][i]*c for j,c in X0.items())for i in range(X)}
        if not any(w for i,w in W0.items()if i not in JA):Ra.append(i)
    assert len(Ra)>=2*min(wa,d)+int(wa>=d)
    # Long axis: desired B columns include the distinguished C missing row X.
    # Choose one occupied pivot column with a nonzero X coordinate, then make
    # all other G2 columns lie in the kernel of e_X while preserving their span.
    # Use ordinary right directions for which an additional edge/vertex/boundary
    # packet is available. Pack a common upper short subspace on the B-row axis.
    ind={(k,tuple(v),l):i for i,(k,v,l)in enumerate(Tags)}
    m=min(wb_small,d-1);H=([L]+[i for i in range(L)if i!=3])[:m] if sparse else[i for i in range(d)if i!=3][:m]
    Ids=(sorted(H,key=lambda i:(i==L,i))+[i for i in range(d)if i not in H])[:s]
    def F0(tag):return factor(U[ind[tag]][1][1],n)
    rho=[F0(('edge',(i,0),8)if i else ('vert',(0,),0))[0]for i in range(d)]
    cap=Echelon();assert all(cap.add(rho[i])for i in Ids)
    cap.add(long)
    chosen=[F0(('column',(h,0 if h else 1),2))[1]for h in H]
    assert len(set(chosen))==m and all(q in R2 for q in chosen)
    RB=tuple(range(n-s-1,n))
    P1=dict(Aq)
    def dual(v):
        V=dict(v);V[X]=V.get(X,0)-sum(w*P1.get(i,0)for i,w in V.items())
        return tuple(sorted((i,x)for i,x in V.items()if x))
    E1=[dual(rho[i])for i in Ids]+[long]
    R1=Echelon();assert all(R1.add(v)for v in E1);added=[]
    for i in range(X):
        v=dual(((i,1),))
        if R1.add(v):added.append(v)
    order=[i for i in range(n)if i not in RB];assert len(order)==len(added)
    B0x,B0i,dG1=basis(n,(*RB,*order),(*E1,*added))
    G1=[list(z)for z in zip(*B0i)];Z1=[list(z)for z in zip(*B0x)]
    assert tuple(sum(Z1[i][j]*P1.get(j,0)for j in range(n))for i in range(n))==tuple(int(i==X)for i in range(n))
    ext=[];H1=Echelon()
    for v in chosen:assert H1.add(v)
    for v in sorted(R2,key=key):
        if len(chosen)+len(ext)==wb:break
        if H1.add(v):ext.append(v)
    B2=chosen+ext;Rgamma=Echelon()
    assert len(B2)==wb and all(Rgamma.add(u)for u in B2)
    extra=[]
    for h,v in zip(H,chosen,strict=True):
        tags=[('edge',(i,h),q)for i in range(d)if i!=h for q in (8,11)]+[('vert',(h,),0),('vert',(h,),5),('boundary',(h,),26)]
        for t in tags:
            assert t in ind,t
            i=ind[t];left,right=F0(t);assert right==v,(t,right,v)
            if not cap.reduce(left):extra.append(i)
    assert len(set(extra))==len(extra)>=m*s+s*min(m,s)+m*int(s==d),(len(extra),m,s)
    Rb0=[i for u in B2 for i in R2[u]]
    assert len(Rb0)==d*wb and not set(d0)&(set(Rb0)|set(extra)) and not set(extra)&set(Rb0)
    I=[[F(i==j)for j in range(n)]for i in range(n)]
    if not wb:
        JB=();G2,Z2,dG2=I,I,F(1)
    else:
        pivot=next(u for u in B2[:wb_small] if dict(u).get(X,0));P=dict(pivot)
        def sub(v):
            V=dict(v);c=F(V.get(X,0),P[X])
            for i,x in P.items():V[i]=V.get(i,0)-c*x
            assert not V[X]
            return tuple(sorted((i,x)for i,x in V.items()if x))
        JB=tuple(range(n-wb,n));small=JB[-wb_small:]
        large=[i for i in JB if i not in small]
        B2b=[sub(u)for u in B2 if u!=pivot]+[pivot]
        order=[i for i in small if i!=X]+large+[X]

        G2,Z2,dG2=basis(n,order,B2b)
        assert all(G2[X][i]==(P[X]if i==X else 0)for i in range(n))
    def dr(A):return [tuple((j,v)for j,v in enumerate(W)if v)for W in A]
    L=[dr(G0),dr(G1),dr(G2)];Q=[dr(zip(*Z0)),dr(zip(*Z1)),dr(zip(*Z2))]
    @cache
    def transform(leg,U):
        v=(leg+1)%3;m=S[v];B=defaultdict(F)
        for h,z in U:
            u0,v0=divmod(h,m)
            for i,a in L[leg][u0]:
                for j,b in Q[v][v0]:
                    if (leg==0 and i in JA and j==X)or(leg==1 and ((i==X and j in JB)or(i in RB and j in small)))or(leg==2 and i==X and j in JC):continue
                    B[i*m+j]+=a*b*z
        return normalize(B)
    A=[];gone=[]
    for i,(w,W) in enumerate(U):
        H,O=zip(*(transform(k,R)for k,R in enumerate(W)),strict=True)
        if not all(H):gone.append(i);continue
        A.append((w*H[0]*H[1]*H[2],O))
    assert not set(Ra)&(set(d0)|set(Rb0)|set(extra))
    assert set(Ra+d0+Rb0+extra)<=set(gone)
    n0=len(A);fn=f"{S[0]}x{S[1]}x{S[2]}_m{n0}_Q_B-E35-one-defect-three-nested-s{s}-A{wa}-B{wb}-C{wc}{'-small'+str(wb_small)if wb_small!=wb else ''}{'-sparse'if sparse else ''}.txt.gz"
    h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/fn),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        F0=Sink()
        put(f'FMMQ1 {S[0]} {S[1]} {S[2]} {n0}\n'.encode())
        for w,G in A:write(F0,w,G)
    doc=dict(source=pa.name,source_rank=r,shape=S,rank=n0,gain=r-n0,short_basis_G0=G0,long_basis_G2=G2,basis_det=[str(dG0),str(dG1),str(dG2)],inner_basis_G1=G1,additional_weak_cohort=extra,A_holes=[i*n+X for i in JA],A_cohort=Ra,B_rectangle_rows=RB,B_holes=sorted({X*n+j for j in JB}|{i*n+j for i in RB for j in small}),C_holes=[X*X+j for j in JC],B_cohort=Rb0,C_cohort=d0,dropped=gone,archive=fn,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
    (HERE/(fn.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2,default=str)+'\n');print({k:v for k,v in doc.items()if k not in ('short_basis_G0','inner_basis_G1','long_basis_G2','A_cohort','B_cohort','C_cohort','additional_weak_cohort','dropped')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:6]),wb_small=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--wb-small=')),None),sparse='--sparse' in sys.argv)
