"""One E35 defect: jointly pack rectangular A and B cohorts with a strong C tail."""
from pathlib import Path
from E35_staircase_A_cohort_optimality import schedule,B_schedule
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import factor,Echelon
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def run(name,wa,wb,wc,s,wb_small=None,ta=1,sparse=False,steps=None,bsteps=None):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;X=2*d;n=X+1;assert S==(X,n,n) and 0<=wb<=n and 0<=wc<=X and 0<=s<=d and 0<=ta<d and 0<=wa<=X
    wb_small=wb if wb_small is None else wb_small;assert 0<=wb_small<=wb and (not wb or wb_small>0)
    bsteps=tuple([s]*wb_small+[0]*(wb-wb_small) if bsteps is None else bsteps);assert len(bsteps)==wb and all(0<=w<=d for w in bsteps) and all(a>=b for a,b in zip(bsteps,bsteps[1:])) and (not bsteps or bsteps[0]==s)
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
    # Label the physical inner suffix with I.  A's t_A columns need g_h
    # for t_A stars; B's s extra rows need the same coordinate basis for
    # independent rho_i.  Use the nonsingular sparse basis g_L=e_L+e_X,
    # g_h-g_L=e_h, h<L, whose e_X row is still a pure coordinate.
    L=d-1;I=[i for i in range(L)if i!=3]+[3]
    hA=([L]+I[:ta-1]) if ta else [];steps=tuple([wa]*ta if steps is None else steps)
    assert len(steps)==ta and all(u>=v for u,v in zip(steps,steps[1:])) and (not steps or (steps[0]==wa and 0<steps[-1]<=X))
    opt,st,slots=schedule(steps,d,ta)
    # Put entitled stars into row order slots, fill all other positions freely.
    rx={j:h for j,h in zip(slots,hA,strict=True)if j is not None}
    tail=iter(h for h in range(d)if h not in rx.values())
    order0=[rx[j]if j in rx else next(tail)for j in range(1,d+1)]
    al=[((i,1),(L,1))if i<L else ((L,1),)for i in order0]
    lower=[((d+i,1),)for i in range(d)]
    JA=tuple(range(X-wa,X));JC=tuple(range(X-wc,X));KA=tuple(range(n-ta,n));RB=tuple(range(n-s-1,n))
    if sparse:
        assert wa==wc==d and len(set(steps))==1
        G0,Z0,dG0=basis(X,JC,tuple(((i,1),)for i in range(d)))
    else:G0,Z0,dG0=basis(X,tuple(reversed(range(X))),al+lower)
    H0=Echelon()
    for v in (al+lower)[:wc]:H0.add(v)
    d0=[i for v,Ix in R0.items()if not H0.reduce(v)for i in Ix]
    assert len(d0)>=d*(wc+int(wc==X))
    order1=tuple(reversed(range(X)))
    gL=((L,1),(X,1))
    G1,Z1,dG1=basis(n,(X,)+order1,(gL,)+tuple(((h,1),)for h in I+[L]+list(range(d,X))))
    assert all(G1[X][i]==int(i==X)for i in range(n))
    ind={(k,tuple(v),l):i for i,(k,v,l)in enumerate(Tags)}
    def support(M,v):return {i for i,row in enumerate(M)if sum(row[j]*x for j,x in v)}
    def tr(M):return tuple(zip(*M))
    Ra=[]
    AH=[{i for i in range(X-w,X)}for w in steps]
    AHset={(i,X-j)for j,X0 in enumerate(AH)for i in X0}
    for h,ax in zip(hA,AH,strict=True):
        g=((h,1),(L,1),(X,1))if h<L else gL
        assert support(Z1,g)<=set(KA)
        q=[('edge',(i,h),r)for i in range(d)if i!=h for r in(6,9)]+[('vert',(h,),r)for r in(1,3)]+[('boundary',(h,),27)]
        for tag in q:
            j=ind[tag];u,v=factor(U[j][1][0],n);assert v==g,(tag,v,g)
            if support(tr(G0),u)<=ax:Ra.append(j)
    assert len(Ra)==opt,(len(Ra),opt)
    def key(q):return (len(q),q)
    Bopt,active_stars,slots,special=B_schedule(bsteps,d);hcount=len(active_stars)
    def F0(tag):return factor(U[ind[tag]][1][1],n)
    rho=[F0(('vert',(i,),0))[0]for i in range(d)]
    js={i for i in slots if i is not None};limit=hcount
    # Compress deadlines' selected row labels into the available nonexceptional
    # h names, preserving every inequality (the sorted occupied rank j >= its ordinal).
    relabel={k:i for i,k in enumerate(sorted(js))};available=iter(I[len(js):d-2]);H=[I[relabel[v]]if v is not None else next(available)for v in slots]
    RBL=[set(range(n-w-1,n)) for w in bsteps]
    for i in range(min(s,d-1)):assert support(tr(G1),rho[I[i]])<=RBL[0]
    Bindex={h:F0(('column',(h,0 if h else 1),2))[1]for h in H}
    placed={j:Bindex[h]for j,h in zip(active_stars,H,strict=True)}
    if special is not None:placed[special]=long
    chosen=list(placed.values())
    assert len(set(chosen))==len(placed) and all(q in R2 for q in chosen)
    ext=[];H1=Echelon()
    for v in chosen:assert H1.add(v)
    for v in sorted(R2,key=lambda v:(not bool(dict(v).get(X)),key(v))):
        if len(chosen)+len(ext)==wb:break
        if H1.add(v):ext.append(v)
    extend=iter(ext);B2=[placed[j] if j in placed else next(extend) for j in range(wb)];Rgamma=Echelon()
    assert len(B2)==wb and all(Rgamma.add(u)for u in B2)
    extra=[]
    for j,h in zip(active_stars,H,strict=True):
        v=Bindex[h];tags=[('edge',(i,h),q)for i in range(d)if i!=h for q in (8,11)]+[('vert',(h,),0),('vert',(h,),5),('boundary',(h,),26)]
        for t in tags:
            assert t in ind,t
            i=ind[t];left,right=F0(t);assert right==v,(t,right,v)
            if support(tr(G1),left)<=RBL[j]:extra.append(i)
    Ts=[]
    if special is not None:
        for h in range(d):
            tag=('boundary',(h,),19);i=ind[tag];u,v=F0(tag);assert u==rho[h] and v==long
            if support(tr(G1),u)<=RBL[special]:Ts.append(i)
        assert len(Ts)==bsteps[special]
    assert len(set(extra))==len(extra) and len(extra)+len(Ts)>=Bopt,(len(extra),len(Ts),Bopt)
    Rb0=[i for v in B2 for i in R2[v]]
    assert len(Rb0)==d*wb and not set(d0)&(set(Rb0)|set(extra)) and not set(extra)&set(Rb0)
    I0=[[F(i==j)for j in range(n)]for i in range(n)]
    if not wb:
        G2,Z2,dG2=I0,I0,F(1)
    else:
        pivot=B2[0];P=dict(pivot);assert P.get(X)
        def sub(v):
            V=dict(v);c=F(V.get(X,0),P[X])
            for i,x in P.items():V[i]=V.get(i,0)-c*x
            assert not V[X]
            return tuple(sorted((i,x)for i,x in V.items()if x))
        B2b=[pivot]+[sub(v)for v in B2[1:]]
        G2,Z2,dG2=basis(n,tuple(range(X,X-wb,-1)),B2b)
        assert all(G2[X][i]==(P[X]if i==X else 0)for i in range(n))
    BHset={(i,X-j)for j,R in enumerate(RBL)for i in R}
    def dr(A):return [tuple((j,v)for j,v in enumerate(W)if v)for W in A]
    L=[dr(G0),dr(G1),dr(G2)];Q=[dr(zip(*Z0)),dr(zip(*Z1)),dr(zip(*Z2))]
    @cache
    def transform(leg,U):
        v=(leg+1)%3;m=S[v];B=defaultdict(F)
        for h,z in U:
            u0,v0=divmod(h,m)
            for i,a in L[leg][u0]:
                for j,b in Q[v][v0]:
                    if (leg==0 and (i,j) in AHset)or(leg==1 and (i,j) in BHset)or(leg==2 and i==X and j in JC):continue
                    B[i*m+j]+=a*b*z
        return normalize(B)
    A=[];gone=[]
    for i,(w,W) in enumerate(U):
        H,O=zip(*(transform(k,R)for k,R in enumerate(W)),strict=True)
        if not all(H):gone.append(i);continue
        A.append((w*H[0]*H[1]*H[2],O))
    assert not set(Ra)&(set(d0)|set(Rb0)|set(extra))
    assert set(Ra+d0+Rb0+extra+Ts)<=set(gone)
    n0=len(A);fn=f"{S[0]}x{S[1]}x{S[2]}_m{n0}_Q_B-E35-one-defect-double-staircase-s{s}-A{wa}x{ta}{chr(45)+chr(95).join(map(str,steps)) if len(set(steps))>1 else chr(0)[:0]}-B{wb}-{'_'.join(map(str,bsteps))}-C{wc}{'-small'+str(wb_small)if wb_small!=wb else ''}{'-sparse'if sparse else ''}.txt.gz"
    h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/fn),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        F0=Sink()
        put(f'FMMQ1 {S[0]} {S[1]} {S[2]} {n0}\n'.encode())
        for w,G in A:write(F0,w,G)
    doc=dict(source=pa.name,source_rank=r,shape=S,rank=n0,gain=r-n0,short_basis_G0=G0,long_basis_G2=G2,basis_det=[str(dG0),str(dG1),str(dG2)],inner_basis_G1=G1,additional_weak_cohort=extra,B_boundary19=Ts,A_holes=sorted(i*n+j for i,j in AHset),A_cohort=Ra,B_rectangle_rows=RB,B_holes=sorted(i*n+j for i,j in BHset),C_holes=[X*X+j for j in JC],B_cohort=Rb0,C_cohort=d0,dropped=gone,guaranteed=r-len(set(Ra+d0+Rb0+extra+Ts)),archive=fn,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
    (HERE/(fn.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2,default=str)+'\n');print({k:v for k,v in doc.items()if k not in ('short_basis_G0','inner_basis_G1','long_basis_G2','A_cohort','B_cohort','C_cohort','additional_weak_cohort','dropped')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:6]),wb_small=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--wb-small=')),None),ta=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--ta=')),1),sparse='--sparse' in sys.argv,steps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--A-steps=')),None),bsteps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--B-steps=')),None))
