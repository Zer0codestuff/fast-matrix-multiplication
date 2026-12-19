"""One E35 defect: jointly pack rectangular A and B cohorts with a strong C tail."""
from pathlib import Path
from itertools import product
from E35_staircase_A_cohort_optimality import schedule,B_schedule
from E35_joint_C_B_deadline_flow import optimal,optimal_full_anchor,optimal_partial_anchor
from fractions import Fraction as F
from collections import defaultdict
from functools import cache
import gzip,sys,json,time,hashlib
from install_E51_column_aggregate import load,read,normalize,write
from scout_band_hole_rankone import factor,Echelon
from materialize_band_hole_rankone import basis
HERE=Path(__file__).resolve().parent

def run(name,wa,wb,wc,s,wb_small=None,ta=1,sparse=False,steps=None,bsteps=None,cs=0,cu=0,paired=False,short_units=False,csteps=None,bfirst=(),cfirst=(),free_units=False,lower_positions=None,filtered_units=False,full_anchor=False,partial_anchor=False,anchor_upper=False,triangle_sentinel=False):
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
    alllower=(wa==0 and wc==cu==d);assert csteps and len(csteps)<n and all(0<=v<=wc for v in csteps)
    raw_C=(wc,)+csteps;raw_C=raw_C+(0,)*max(0,wb-len(raw_C));lower_positions=tuple(range(1,cu+1))if lower_positions is None else lower_positions
    assert tuple(sorted(set(lower_positions)))==lower_positions and len(lower_positions)==cu and all(1<=x<=wc for x in lower_positions)
    lower_at=lambda w:sum(j<=w for j in lower_positions)
    cste=(wc,)+tuple(lower_at(w)for w in raw_C[1:])
    assert d>=5 and not sparse and 1<=cs<=d-3 and (alllower or (1<=cu<=d-2 and 2*cu+2<=wc<=2*d) or (ta==0 and 1<=cu<=d-1 and 2*cu<=wc<=2*d))
    has_anchor=full_anchor or partial_anchor;assert not (full_anchor and partial_anchor)
    assert not anchor_upper or (partial_anchor and not free_units and not filtered_units and not short_units)
    assert not triangle_sentinel or (anchor_upper and ta==0 and cu>=2 and wc==2*cu and all(c==wc for c in raw_C))
    assert not partial_anchor or (not alllower and 0<=ta<=d-2 and not paired and 1<=cu<=d-2 and 2*cu+2*int(bool(ta))<=wc and (ta==0 or wa<wc) and any(cste[1:]) and lower_positions==tuple(range(1,cu+1)))
    qC=sum(c==d for c in raw_C)
    assert not full_anchor or (alllower and ta==0 and not paired and qC>=2 and all(c==0 for c in raw_C[qC:]))
    free_short=(ta==0 and not alllower and 2*cu+2>wc)
    L=d-1;I=[i for i in range(L)if i!=3]+[3];assert len(set(bfirst))==len(bfirst) and all(j in I[:-1]for j in bfirst);I=list(bfirst)+[i for i in I if i not in bfirst]
    if has_anchor:
        assert not bfirst and not cfirst
        I=[i for i in range(1,L)if i!=3]+[0,3]
    hA=([L]+I[:ta-1]) if ta else [];steps=tuple([wa]*ta if steps is None else steps)
    assert len(steps)==ta and all(u>=v for u,v in zip(steps,steps[1:])) and (not steps or ((not steps or (steps[0]==wa and 0<steps[-1]<=X))))
    opt,st,slots=schedule([w-lower_at(w)for w in steps],d,ta)
    # Put entitled stars into row order slots, fill all other positions freely.
    rx={j:h for j,h in zip(slots,hA,strict=True)if j is not None}
    tail=iter(h for h in (([j for j in range(1,L)if j!=2]+[2,0,L]) if free_short else sorted(range(d),key=lambda j:(j in (0,2,L),j)))if h not in rx.values())
    order0=[rx[j]if j in rx else next(tail)for j in range(1,d+1)]
    al=[((i,1),(L,1))if i<L else ((L,1),)for i in order0]
    lower_labels=list(range(d))if alllower else order0[:cu] if free_short else sorted((h for h in order0[:min(d,wc-cu)]if 1<=h<L),key=lambda h:h==2)[:cu];assert len(lower_labels)==cu
    lc=[h for h in lower_labels if h!=2 and 1<=h<L]+[h for h in range(1,L)if h!=2 and h not in lower_labels]
    eleg=[h for h in lower_labels if h!=2 and 1<=h<L];assert len(set(cfirst))==len(cfirst) and all(h in eleg for h in cfirst);eleg=list(cfirst)+[h for h in eleg if h not in cfirst];lower_labels=eleg+[h for h in lower_labels if h not in eleg]
    at=None
    if full_anchor:
        joint,plan,anchor=optimal_full_anchor(d,bsteps,cste[:qC]);lc=[h for h in range(1,d)if h!=2]+[2]
    elif partial_anchor:
        joint,plan,anchor,at=optimal_partial_anchor(d,bsteps,tuple(min(c,cu)for c in cste),cu,physical_widths=raw_C if anchor_upper else None,upper_anchor_ordinal=min(d,wc-cu)if anchor_upper and ta else None)
        lc=[h for h in range(1,L)if h!=2]
        if ta:
            rshort=min(d,wc-cu)
            if rshort==d and wc-cu>d:
                # The actual alpha0 slot is d+cu: still require it outside A.
                assert wa<d+cu
            z=order0.index(0);assert rshort not in rx and z+1 not in rx
            order0[rshort-1],order0[z]=order0[z],order0[rshort-1]
            lower_labels=[h for h in order0[:rshort]if h in lc][:cu-1];assert len(lower_labels)==cu-1
            lower_labels.insert(at-1,0);assert all(order0[j-1]==h for j,h in rx.items())
        else:
            if triangle_sentinel:
                S0=[k for m,j,k,v in plan if m=='C'];mk=[k for k in S0 if k is not None]
                force3=len(S0)>len(mk);assert mk and (force3 or len(mk)>=2)
                fill={at:0,mk[0]:2}
                if not force3:fill[mk[1]]=3
                names=iter(h for h in range(1,L)if h not in (2,3))
                lower_labels=[fill[k]if k in fill else next(names)for k in range(1,cu+1)]
                lc=[3]+[h for h in range(1,L)if h not in (2,3)]+[2]
            else:lower_labels=lc[:cu-1];lower_labels.insert(at-1,0)
            order0=lower_labels+[h for h in range(d)if h not in lower_labels]
        al=[((i,1),(L,1))if i<L else ((L,1),)for i in order0]
    else:joint,plan,anchor=(*optimal(d,bsteps,cste,cu,len(eleg),alllower=alllower),None)
    mC=tuple((j,k)for m,j,k,v in plan if m=='C');mB=tuple((j,k)for m,j,k,v in plan if m=='B');special=next((j for m,j,k,v in plan if m=='X'),None)
    usedC={lower_labels[k-1]for j,k in mC if k is not None};Cfree=iter(h for h in lc if h not in usedC)
    Cplace={j:lower_labels[k-1] if k is not None else next(Cfree)for j,k in mC};Cstars=list(Cplace.values());assert len(set(Cstars))==len(Cplace)
    b_used={I[k-1]for j,k in mB if k is not None};Bfree=iter(h for h in I[:d-2-int(has_anchor)]if h not in b_used)
    H=[I[k-1]if k is not None else next(Bfree)for j,k in mB];active_stars=[j for j,k in mB]
    if free_units:
        assert ta==0 and (alllower or wc-cu>=d)
        al=[((i,1),)for i in order0]
    if filtered_units:
        rank_L=order0.index(L)+1;assert rank_L<=wc-cu
        bound=min([wc-cu]+[w-lower_at(w)for w in steps if w-lower_at(w)>=rank_L])
        al=[((i,1),)if j<bound else al[j]for j,i in enumerate(order0)]
    if short_units:
        assert ta==1 and wa==wc and L in order0[:wc-cu]
        al=[((i,1),)if j<wc-cu else al[j]for j,i in enumerate(order0)]
    lower_first=[((d+i,1),)for i in lower_labels]
    lower_extra=[((d+i,1),)for i in range(d)if i not in lower_labels]
    lcx=iter(lower_first);others=iter(al+lower_extra);js=set(lower_positions);short_basis=[next(lcx)if j in js else next(others)for j in range(1,X+1)]
    JA=tuple(range(X-wa,X));JC=tuple(range(X-wc,X));KA=tuple(range(n-ta,n));RB=tuple(range(n-s-1,n))
    G0,Z0,dG0=basis(X,tuple(reversed(range(X))),short_basis)
    if partial_anchor and ta:assert all(not G0[0][j]for j in JA)
    H0=Echelon()
    for v in short_basis[:wc]:H0.add(v)
    d0=[i for v,Ix in R0.items()if not H0.reduce(v)for i in Ix]
    assert len(d0)>=(d if alllower else d*(wc+int(wc==X))),(len(d0),wc,d)
    order1=tuple(reversed(range(X)))
    gL=((L,1),(X,1)) if not free_units else long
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
    def F0(tag):return factor(U[ind[tag]][1][1],n)
    def F2(tag):return factor(U[ind[tag]][1][2],X)
    rC={h:((d,1),(d+h,-1))if h<L else ((d,1),)for h in Cstars}
    if has_anchor:rC[-1]=((0,1),)
    rho=[F0(('vert',(i,),0))[0]for i in range(d)]
    RBL=[set(range(n-w-1,n)) for w in bsteps]
    Bindex={h:F0(('column',(h,0 if h else 1),2))[1]for h in H}
    placed={j:Bindex[h]for j,h in zip(active_stars,H,strict=True)}
    bc={h:F0(('column',(h,0),5))[1]for h in Cstars}
    placed.update((j,bc[h])for j,h in Cplace.items()if j<wb)
    external={bc[h]for j,h in Cplace.items()if j>=wb}
    if has_anchor:
        g0=F0(('column',(0,1),2))[1]
        if anchor<wb:placed[anchor]=g0
        else:external.add(g0)
    if special is not None:placed[special]=long
    # The common chart pivot at X is in every C and B missing band.
    alpha_pair={h:F0(('column',(h,0),2))[1]for h in Cstars}
    if paired:
        for h in Cstars:
            if alpha_pair[h]in placed.values():continue
            j=next((k for k in range(wb)if k not in placed),None)
            if j is not None:placed[j]=alpha_pair[h]
    if wb and 0 not in placed:placed[0]=long if long not in placed.values() else next(v for v in R2 if v not in placed.values() and dict(v).get(X) and not any(sum(dict(v).get(i,0)*x for i,x in W)for W in rC.values()))
    U0=Echelon();assert all(U0.add(v)for v in placed.values())
    ext=[]
    for v in sorted(R2,key=lambda v:(not bool(dict(v).get(X)),key(v))):
        if len(placed)+len(ext)==wb:break
        if v not in external and U0.add(v):ext.append(v)
    extend=iter(ext);B2=[placed[j] if j in placed else next(extend)for j in range(wb)]
    assert len(B2)==wb and all(v in R2 for v in B2)
    extra=[]
    for j,h in zip(active_stars,H,strict=True):
        v=Bindex[h];tags=[('edge',(i,h),q)for i in range(d)if i!=h for q in (8,11)]+[('vert',(h,),0),('vert',(h,),5),('boundary',(h,),26)]
        for t in tags:
            i=ind[t];left,right=F0(t);assert right==v,(t,right,v)
            if support(tr(G1),left)<=RBL[j]:extra.append(i)
    Ts=[]
    if special is not None:
        for h in range(d):
            tag=('boundary',(h,),19);i=ind[tag];u,v=F0(tag);assert u==rho[h] and v==long
            if support(tr(G1),u)<=RBL[special]:Ts.append(i)
        assert len(Ts)==bsteps[special]

    Cex=[]
    for j,h in Cplace.items():
        tags=[('edge',(h,i),q)for i in range(d)if i!=h for q in (1,4)]+[('vert',(h,),2),('vert',(h,),4),('boundary',(h,),16)]
        if j>=wb:tags.extend(('column',(h,i),5)for i in range(d+1)if i!=h)
        for t in tags:
            if (full_anchor or triangle_sentinel)and t==('edge',(2,3),4):assert t not in ind;continue
            i=ind[t];left,right=F2(t);assert left==rC[h],(t,left,rC[h])
            if support(Z0,right)<=set(range(X-raw_C[j],X)):Cex.append(i)
    if has_anchor:
        C0tags=[('edge',(0,i),6)for i in range(1,d)]+[('vert',(0,),1),('vert',(0,),5),('boundary',(0,),20)]+[('column',(0,i),2)for i in range(1,d+1)]
        if anchor_upper:C0tags.extend([('edge',(0,j),slot)for j in range(1,d) for slot in (2,7)]+[('boundary',(0,),slot)for slot in(14,17,18)])
        for t in C0tags:
            if anchor<wb and t[0]=='column':continue
            i=ind[t];left,right=F2(t);assert left==rC[-1]and (anchor_upper or all(q>=d for q,w in right))
            if support(Z0,right)<=set(range(X-raw_C[anchor],X)):Cex.append(i)
        def add0(a,b):
            K=dict(a)
            for i,v in b:K[i]=K.get(i,0)+v
            return tuple(sorted((i,v)for i,v in K.items()if v))
        for j,h in Cplace.items():
            i=ind['edge',(h,0),11];left,right=factor(U[i][1][2],X);assert left==add0(rC[-1],rC[h])and all(q>=d for q,w in right)
            if support(Z0,right)<=set(range(X-min(raw_C[anchor],raw_C[j]),X)):Cex.append(i)
            if anchor_upper:
                i=ind['edge',(0,h),10];R=defaultdict(dict)
                for q,v in U[i][1][2]:
                    x,y=divmod(q,X);R[x][y]=v
                assert set(R)=={0,d,d+h} and {k:-v for k,v in R[d].items()}==R[d+h]
                if support(Z0,R[0].items())<=set(range(X-raw_C[anchor],X))and support(Z0,R[d].items())<=set(range(X-raw_C[j],X)):Cex.append(i)
    added_tri=[]
    if triangle_sentinel:
        def addR(a,b):
            Q=dict(a)
            for x,v in b.items():Q[x]=Q.get(x,0)+v
            return {x:v for x,v in Q.items()if v}
        matched=set(lower_labels)&set(Cstars)
        assert 2 in matched and 3 in Cstars
        for h in (0,*sorted(matched-{2,3})):
            i=ind['tri',(3,h,2),1];R=defaultdict(dict)
            for q,v in U[i][1][2]:
                x,y=divmod(q,X);R[x][y]=v
            if h:
                assert set(R)=={d,d+3,d+h}
                assert not addR(R[d],addR(R[d+3],R[d+h]))
            else:assert set(R)=={d,d+3}and not addR(R[d],R[d+3])
            assert all(support(Z0,W.items())<=set(range(X-wc,X))for W in R.values())
            Cex.append(i);added_tri.append(i)
        joint+=len(added_tri)-int(3 in matched)
    assert len(Cex)+len(extra)+len(Ts)>=joint,(len(Cex),len(extra),len(Ts),joint)
    Rb0=[i for v in B2 for i in R2[v]]
    blocks=[Ra,Rb0,d0,extra,Ts,Cex];assert len(set(sum(blocks,[])))==sum(map(len,blocks))
    def dot(u,v):return sum(dict(u).get(i,0)*w for i,w in v)
    def add(u,v,m):
        Sx=dict(u)
        for i,z in v:Sx[i]=Sx.get(i,0)+m*z
        return tuple(sorted((i,zz)for i,zz in Sx.items()if zz))
    p=B2[0] if wb else long;px=dict(p)[X];assert all(not dot(p,W)for W in rC.values())
    def cleanX(v):return add(v,p,-F(dict(v).get(X,0),px))
    pivots={h:cleanX(add(bc[h],alpha_pair[h],-1)if paired and alpha_pair[h]in B2 and bc[h]in B2 else bc[h])for h in Cstars}
    if has_anchor:pivots[-1]=cleanX(g0)if anchor<wb else ((0,1),)
    for h,k in product(rC,repeat=2):assert bool(dot(pivots[h],rC[k]))==(h==k)
    def clean(v):
        v=cleanX(v)
        for h,W in rC.items():v=add(v,pivots[h],-F(dot(v,W),dot(pivots[h],W)))
        return v
    fixed={0:p};fixed.update((j,pivots[h])for j,h in Cplace.items());fixed.update((j,clean(B2[j]))for j in range(1,wb)if j not in Cplace)
    if has_anchor:fixed[anchor]=pivots[-1]
    ER=Echelon();assert all(ER.add(v)for v in fixed.values())
    spare=iter(clean(((i,1),))for i in range(n));GV=[]
    for j in range(n):
        if j in fixed:v=fixed[j]
        else:
            v=next(v for v in spare if ER.add(v))
        GV.append(v)
    G2,Z2,dG2=basis(n,tuple(range(X,-1,-1)),GV)
    assert all(G2[X][i]==(px if i==X else 0)for i in range(n))
    for j,h in Cplace.items():assert support(tr(G2),rC[h])=={X-j}
    if has_anchor:assert support(tr(G2),rC[-1])=={X-anchor}
    for j in (*active_stars, *((special,)if special is not None else ())):assert support(Z2,B2[j])<={X,X-j}
    BHset={(i,X-j)for j,R in enumerate(RBL)for i in R}
    CHset={(X-i,j)for i,v in enumerate(raw_C)for j in range(X-v,X)}
    def dr(A):return [tuple((j,int(v)if v.denominator==1 else v)for j,v in enumerate(W)if v)for W in A]
    L=[dr(G0),dr(G1),dr(G2)];Q=[dr(zip(*Z0)),dr(zip(*Z1)),dr(zip(*Z2))]
    @cache
    def transform(leg,U):
        v=(leg+1)%3;m=S[v];B=defaultdict(int)
        for h,z in U:
            u0,v0=divmod(h,m)
            for i,a in L[leg][u0]:
                for j,b in Q[v][v0]:
                    if (leg==0 and (i,j) in AHset)or(leg==1 and (i,j) in BHset)or(leg==2 and (i,j) in CHset):continue
                    B[i*m+j]+=a*b*z
        return normalize(B)
    A=[];gone=[]
    for i,(w,W) in enumerate(U):
        H,O=zip(*(transform(k,R)for k,R in enumerate(W)),strict=True)
        if not all(H):gone.append(i);continue
        A.append((w*H[0]*H[1]*H[2],O))
    assert not set(Ra)&(set(d0)|set(Rb0)|set(extra))
    assert set(Ra+d0+Rb0+extra+Ts+Cex)<=set(gone)
    n0=len(A);fn=f"{S[0]}x{S[1]}x{S[2]}_m{n0}_Q_B-E35-one-defect-coupled-flow-s{s}-A{wa}x{ta}{chr(45)+chr(95).join(map(str,steps)) if len(set(steps))>1 else chr(0)[:0]}-B{wb}-{'_'.join(map(str,bsteps))}-C{wc}x{cu}x{'_'.join(map(str,csteps))}{chr(45)+chr(112)+chr(111)+chr(115)+chr(95).join(map(str,lower_positions)) if lower_positions!=tuple(range(1,cu+1)) else chr(0)[:0]}{chr(45)+chr(112)+chr(97)+chr(105)+chr(114) if paired else chr(0)[:0]}{chr(45)+chr(98)+chr(95).join(map(str,bfirst)) if bfirst else chr(0)[:0]}{chr(45)+chr(99)+chr(95).join(map(str,cfirst)) if cfirst else chr(0)[:0]}{chr(45)+chr(117)+chr(110)+chr(105)+chr(116) if free_units else chr(0)[:0]}{chr(45)+chr(102)+chr(117) if filtered_units else chr(0)[:0]}{chr(45)+chr(117)+chr(110)+chr(105)+chr(116) if short_units else chr(0)[:0]}{'-small'+str(wb_small)if wb_small!=wb else ''}{'-sparse'if sparse else ''}.txt.gz"
    if has_anchor:fn=fn.removesuffix('.txt.gz')+('-full-anchor'if full_anchor else f'-partial-anchor{anchor}-{at}')+('-upper'if anchor_upper else '')+('-tri-sentinel'if triangle_sentinel else '')+'.txt.gz'
    h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/fn),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        F0=Sink()
        put(f'FMMQ1 {S[0]} {S[1]} {S[2]} {n0}\n'.encode())
        for w,G in A:write(F0,w,G)
    doc=dict(source=pa.name,source_rank=r,shape=S,rank=n0,gain=r-n0,short_basis_G0=G0,long_basis_G2=G2,basis_det=[str(dG0),str(dG1),str(dG2)],inner_basis_G1=G1,additional_weak_cohort=extra,B_boundary19=Ts,A_holes=sorted(i*n+j for i,j in AHset),A_cohort=Ra,B_rectangle_rows=RB,B_holes=sorted(i*n+j for i,j in BHset),C_holes=sorted(i*X+j for i,j in CHset),B_cohort=Rb0,C_cohort=d0,C_lower_extra=Cex,lower_positions=lower_positions,flow_proven_score=joint,flow_assignments=plan,C_anchor_position=anchor,C_anchor_short_ordinal=at,C_placed_names=Cplace,C_triangle_sentinel=added_tri,dropped=gone,guaranteed=r-len(set(Ra+d0+Rb0+extra+Ts+Cex)),archive=fn,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
    (HERE/(fn.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2,default=str)+'\n');print({k:v for k,v in doc.items()if k not in ('short_basis_G0','inner_basis_G1','long_basis_G2','A_cohort','B_cohort','C_cohort','additional_weak_cohort','dropped')},flush=True)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:6]),wb_small=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--wb-small=')),None),ta=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--ta=')),1),sparse='--sparse' in sys.argv,steps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--A-steps=')),None),bsteps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--B-steps=')),None),cs=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--C-s=')),0),cu=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--C-u=')),0),paired='--paired' in sys.argv,short_units='--short-units' in sys.argv,csteps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--C-steps=')),None),bfirst=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--B-first=')),()),cfirst=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--C-first=')),()),free_units='--free-units' in sys.argv,lower_positions=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--lower-positions=')),None),filtered_units='--filtered-units' in sys.argv,full_anchor='--full-anchor' in sys.argv,partial_anchor='--partial-anchor' in sys.argv,anchor_upper='--anchor-upper' in sys.argv,triangle_sentinel='--triangle-sentinel' in sys.argv)
