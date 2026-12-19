"""E51 row-sheared defect, two weighted column-defect cohorts on adjacent B/C legs."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import factor,Echelon
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def run(name,wb,wc,tails=False,inherit=False):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    a,n,n0=S;d=n//2;X=2*d;k0=X-a
    assert n==n0==2*d+1 and 1<=k0<=d-4 and 0<=wb<=n and 0<=wc<=a and wb+wc>0
    preH=[]
    if inherit:
        assert wc==0 and wb>0
        C0=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-certificate.json').read_text())
        preH=C0.get('C_holes',[C0['C_hole']]if 'C_hole' in C0 else []);assert preH and all(u//a==X for u in preH)
        for w,G in U:assert not any(u in preH for u,v in G[2])
    Tags=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    K=[defaultdict(list),defaultdict(list)];long=((X,1),)
    for i,(tag,ij,slot)in enumerate(Tags):
        for leg in (1,2):
            V=U[i][1][leg];q=S[(leg+1)%3]
            if not all(j//q==X for j,v in V):continue
            u,v=factor(V,q);assert u==long and tag=='column'
            K[leg-1][v].append(i)
    R0,R2=K[1],K[0]
    E0=Echelon();rank0=sum(E0.add(u)for u in R0);E2=Echelon();rank2=sum(E2.add(u)for u in R2)
    assert (inherit or rank0==a)and rank2==n
    assert len(R2)==n and all(len(V)==d-k0 for V in R2.values())
    assert inherit or (len(R0)==a+1 and sorted(map(len,R0.values()))==[d-1]+[d]*(2*d-2*k0+1)+[d+1]*(k0-1))
    def key(q):return (len(q),q)
    Z0=Echelon();B0=[]
    for u in sorted(R0,key=lambda q:(-len(R0[q]),len(q),q)):
        if len(B0)<wc and Z0.add(u):B0.append(u)
    d0=[i for v,I in R0.items()if not Z0.reduce(v)for i in I]
    assert len(d0)>=d*wc+min(k0-1,wc)+(d-1)*int(wc==a)
    B2=sorted(R2,key=key)[:wb];G0=Echelon()
    assert all(G0.add(u)for u in B2)
    Rb0=[i for u in B2 for i in R2[u]]
    assert len(Rb0)==(d-k0)*wb and not set(d0)&set(Rb0)
    JC=tuple(i%a for i in preH)if inherit else tuple(range(a-wc,a))if tails else tuple(range(wc))
    G0,Z0,dG0=basis(a,()if inherit else JC,B0)
    I=[[F(i==j)for j in range(n)]for i in range(n)]
    if not wb:
        JB=();G2,Z2,dG2=I,I,F(1)
    else:
        pivot=next(u for u in B2 if dict(u).get(X,0));P=dict(pivot)
        def sub(v):
            V=dict(v);c=F(V.get(X,0),P[X])
            for i,x in P.items():V[i]=V.get(i,0)-c*x
            assert not V[X]
            return tuple(sorted((i,x)for i,x in V.items()if x))
        JB=tuple(range(n-wb,n))if tails else tuple(range(wb-1))+(X,)
        B2b=[sub(u)for u in B2 if u!=pivot]+[pivot]
        G2,Z2,dG2=basis(n,JB,B2b)
        assert all(G2[X][i]==(P[X]if i==X else 0)for i in range(n))
    def dr(A):return [tuple((j,v)for j,v in enumerate(W)if v)for W in A]
    L=[dr(G0),dr(I),dr(G2)];Q=[dr(zip(*Z0)),dr(I),dr(zip(*Z2))]
    @cache
    def transform(leg,U):
        v=(leg+1)%3;m=S[v];B=defaultdict(F)
        for h,z in U:
            u0,v0=divmod(h,m)
            for i,a in L[leg][u0]:
                for j,b in Q[v][v0]:
                    if (leg==1 and i==X and j in JB)or(leg==2 and i==X and j in JC):continue
                    B[i*m+j]+=a*b*z
        return normalize(B)
    A=[];gone=[]
    for i,(w,W) in enumerate(U):
        H,O=zip(*(transform(k,R)for k,R in enumerate(W)),strict=True)
        if not all(H):gone.append(i);continue
        A.append((w*H[0]*H[1]*H[2],O))
    assert set(d0+Rb0)<=set(gone)
    n0=len(A);fn=f"{S[0]}x{S[1]}x{S[2]}_m{n0}_Q_B-E51-dual-cohort-B{wb}-C{wc}{'-tail'if tails else ''}{'-inherited-C'if inherit else ''}.txt.gz"
    h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/fn),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        F0=Sink()
        put(f'FMMQ1 {S[0]} {S[1]} {S[2]} {n0}\n'.encode())
        for w,G in A:write(F0,w,G)
    doc=dict(source=pa.name,source_rank=r,shape=S,rank=n0,gain=r-n0,inherited_C_holes=preH,short_basis_G0=G0,long_basis_G2=G2,basis_det=[str(dG0),str(dG2)],B_holes=[X*n+j for j in JB],C_holes=[X*a+j for j in JC],B_cohort=Rb0,C_cohort=d0,dropped=gone,archive=fn,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
    (HERE/(fn.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2,default=str)+'\n');print({k:v for k,v in doc.items()if k not in ('short_basis_G0','long_basis_G2','B_cohort','C_cohort','dropped')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:4]),tails='--tails' in sys.argv,inherit='--inherit-C' in sys.argv)
