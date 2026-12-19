"""Compile independent exact E39 A/B physical fills, only local proof inputs."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random
from pathlib import Path
from functools import cache
from itertools import product
import json,sys,time,gzip,hashlib
from math import lcm,gcd
from E37_odd_deleted_row_fill import tkey,integrate_cubic,multi_ghost
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE,N,System
from optimize_E35_odd_adjoint import gauge
from e20_lane_adjoint import synth
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply

def complete_B_formula(A,O,I,K,d,K0=None,trim=False):
    """The exact full-row pivot solve for the odd remaining B column width."""
    L=d-1;t=d-2
    raw=lambda tag:N(A,O[I[tkey(tag)]])
    cube=lambda V,bar=0:raw(('cube',V,bar))
    G=-cube((1,2,L)) if K0 is None else raw(('edge',(2,0),3));D={};Pbar={};Qbar={};Pdiag={};qD={}
    for h in K:
        qD[h]=cube((1,h,d))
        q1=raw(('edge',(1,h),3))-raw(('virtual-zero-point',(h,),0)) if trim else -cube((2,h,1),1)
        D[h]=cube((1,3,2)) if h==3 else -raw(('tri',(0,h,1),0))+q1
        for j in range(d):
            if j in K:continue
            v=(2,h,j) if j in (0,1) else (1,h,j)
            Pbar[h,j]=raw(('edge',(j,h),3))-D[h]-G if K0 is not None and j not in K0 and j!=0 and (h,j)!=(3,2) else -G-cube(v,0);Qbar[h,j]=q1-G if j==1 else -G-cube(v,1)
        Pdiag[h]=raw(('column',(h,0),1))-Pbar[h,0]
    for h in K:
        for j in K:
            if j==h:Pbar[h,j]=Qbar[h,j]=A.zero;continue
            Pbar[h,j]=-G-cube((1,h,j),0)-Pbar[j,1]
            Qbar[h,j]=-G-cube((1,h,j),1)-Qbar[j,1]
    Z=sum(D.values(),A.zero)/(2*t);out=[]
    for h in K:
        x=Pdiag[h]-G+Z-qD[h];pL=Pdiag[h]+Pbar[h,L];u=[Pbar[h,j]-Pbar[h,L] for j in range(L)]+[pL-x]
        v=[D[h]+Pbar[h,j]-Qbar[h,j] for j in range(L)];v.append(D[h]+Pbar[h,L]-Qbar[h,L]+sum(v,A.zero))
        out.extend((*u,*v,x))
    assert len(out)==len(K)*(2*d+1)
    return out

def pi_A_formula(A,O,I,K,d,mode):
    """Solve all A upper rows using the same O(kd) rule as the ordinary clean fill."""
    L=d-1 # A could have a lowered width; callers append the physical zeros.
    raw=lambda tag:N(A,O[I[tkey(tag)]])
    cube=lambda V:raw(('cube',V,0))
    P={};diag={h:cube((0,h,d)) for h in K}
    for h in K:
        for j in range(d):
            if j in K:continue
            if j==0 and mode.endswith('-omit0'):P[h,j]=-cube((1,h,0));continue
            u,v=(j,h) if mode.startswith('incoming') and j else (h,j)
            P[h,j]=raw(('edge',(u,v),4))
    for h in K:
        for j in K:
            P[h,j]=A.zero if j==h else -cube((0,h,j))-P[j,0]
    return {h:[P[h,j]-P[h,L] for j in range(L)]+[diag[h]+P[h,L]] for h in K}

def uniform_E40_shape(n,KA,KB):
    """Formula-only tag provenance; no reference witness is needed for uniform families."""
    d=n//2;L=d-1;assert n==2*d+1 and d>=5 and 3 in KB and set(KB)<=set(KA)<=set(range(3,L));assert KA==sorted(set(KA)) and KB==sorted(set(KB))
    cube=lambda V,b=0:tkey(('cube',V,b))
    JA=[cube((0,1,2)),*[cube((0,h,d)) for h in KA]]
    JA += [cube((0,h,j) if j else (1,h,0)) for h in KA for j in range(d) if j not in KA and (h,j) not in ((3,2),(3,0))]
    JA += [cube((0,h,j)) for h in KA for j in KA if j!=h and h!=3]
    JB=[cube((1,2,L)),*[cube((1,h,d)) for h in KB]]
    for h in KB:
        JB += [cube((2,h,j) if j in (0,1) else (1,h,j),b) for j in range(d) if j!=h for b in (0,1)]
    JB += [('tri',(0,h,1),0) for h in KB if h!=3]+[('column',(h,0),1) for h in KB]
    assert len(set(JA+JB))==len(JA)+len(JB)==len(KA)*(d-1)+len(KB)*n
    return dict(shape=[2*d-len(KA),2*d-len(KB),n],source=f'{2*d}x{2*d}x{n}_mformula',artifact=None,sha256_uncompressed=None,cuts=[KA,KB],pivots=JA+JB)

def run(cert,cubic=False,clean=False,fast=False,square_full=False,second_cubic=False,pi=False,piA=None,balC=False,balA=False,partialA=False,compactA=False,cube_pivots=False,bulk_selected=False,bulk_rect=False,trim_bulk=False,fused_color=False):
    start=time.monotonic();assert not second_cubic or cubic;assert not cube_pivots or (compactA and cubic);assert not bulk_selected or (cube_pivots and second_cubic);assert not bulk_rect or bulk_selected;assert not trim_bulk or (bulk_selected and pi);assert not fused_color or trim_bulk
    nominal=isinstance(cert,tuple)
    if nominal:
        assert clean and not square_full
        n,KA,KB=cert;Z=uniform_E40_shape(n,KA,KB);cert_name=f'formula n={n},KA={KA},KB={KB}'
    else:Z=json.loads(cert.read_text());cert_name=cert.name
    a,b,c_phys=Z['shape'];S0=list(map(int,Path(Z['source']).name.split('_m')[0].split('x')));n=max(S0) if max(S0)%2 else max(S0)+1;d=n//2;t=d-2;P,Q=rebase(n);axes=tuple(j for j,x in enumerate(S0) if x<n);Fill,S=explicit_completion(n,axes);assert S==S0;M=raw_module(n,False)
    KK=Z['cuts'];projections=tuple((p,d,tuple(d+j for j in q)) for p,q in enumerate(KK));old=drops(d,axes,True)
    if clean:
        for k in (4,11):old.remove(('edge',(2,3),k));assert ('edge',(1,2),k) not in old;old.add(('edge',(1,2),k))
    tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old];I={tkey(t):i for i,t in enumerate(tags)}
    assert len(I)==len(tags);JA=tuple(I[tkey(x)] for x in Z['pivots']);split=len(KK[0])*(d-1);J=[JA[:split],JA[split:]]
    if square_full:
        assert S[2]==2*d and 3 in KK[1];cube=lambda V,c=0:I[tkey(('cube',V,c))];K=KK[1];L=d-1
        J[1]=[cube((1,2,L))]+[cube((1,h,d)) for h in K];omit=(max(K) if len(K)>1 else 3)
        J[1].extend(cube((1,h,d),1) for h in K if h!=omit)
        for h in K:
            for j in range(d):
                if j==h:continue
                V=(2,h,j) if j in (0,1) else (1,h,j)
                J[1].extend(cube(V,c) for c in (0,1))
        assert len(set(J[1]))==len(J[1])==len(K)*S[2]
    full_B=len(J[1])==len(KK[1])*S[2];assert full_B or len(J[1])==len(KK[1])*d
    if pi:
        J[1]=list(J[1]);assert full_B and S[2]==n
        J[1][J[1].index(I[tkey(('cube',(1,2,d-1),0))])]=I['edge',(2,0),3]
        for h in KK[1]:
            for i in range(1,d):
                if i in KK[0] or (h,i)==(3,2):continue
                V=(2,h,i) if i==1 else (1,h,i);q=I[tkey(('cube',V,0))]
                J[1][J[1].index(q)]=I['edge',(i,h),3]
        assert len(J[1])==len(set(J[1]))

    target=None
    if not nominal:
        side=E/(Z['artifact'].removesuffix('.txt.gz')+'-tags.json');target={tkey(t) for t in json.loads(side.read_text())};assert len(target)==Z['rank'] and not target&{tkey(tags[i]) for i in JA}
    if clean or square_full or pi or piA:
        if clean:J[0],_=multi_ghost(I,d,tuple(KK[0]),True)
        if piA:
            assert clean and piA in ('incoming','outgoing','incoming-omit0','outgoing-omit0')
            J[0]=list(J[0])
            for h in KK[0]:
                for i in range(d):
                    if i in KK[0] or (i==0 and piA.endswith('-omit0')):continue
                    V=(1,h,0) if i==0 else (0,h,i)
                    u,v=(i,h) if piA.startswith('incoming') and i else (h,i)
                    q=I[tkey(('cube',V,0))];J[0][J[0].index(q)]=I['edge',(u,v),4]
            assert len(set(J[0]))==len(J[0])
        if trim_bulk:
            for h in KK[1]:
                k0=I[tkey(('cube',(2,h,1),1))];t0=('virtual-zero-point',(h,),0);i=len(tags);tags.append(t0);I[t0]=i
                J[1][J[1].index(k0)]=i
        assert set(J[0]).isdisjoint(J[1]);kill=set(J[0])|set(J[1]);support=[i for i,t in enumerate(tags) if i not in kill]
    else:
        support=[i for i,t in enumerate(tags) if tkey(t) in target];assert len(support)==len(target)
    dead=set(old)|{t for i,t in enumerate(tags) if i not in set(support)}
    TT=[];OOOO=[];records=[];A_balance_checks=0
    for p,K in enumerate(KK):
        anchor=(1,2) if clean and p==0 else None
        fast_here=fast and ((p==1 and not full_B) or (p==0 and clean));fast_full=fast and p==1 and full_B and S[2]==n
        aq=(balA or partialA) and p==0;balAopts=dict(balanced_cols=set(KK[1]) if balA else None,balance_exclude=set(KK[0]) if cubic else None,high_balance_rows=set(KK[0]) if partialA else None) if aq else {}
        V0=build_map(n,p,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections,gamma_anchor=anchor,metadata_K=tuple(range(d+1)) if fast_here else tuple([1,*KK[1]]) if p==1 and trim_bulk else None,**balAopts);A0,U0=V0[:2]
        V=build_map(n,p,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections,row_ghost=True,metadata_K=KK[0] if p==0 and cubic else tuple([1,*KK[1]]) if p==1 and second_cubic and bulk_selected else KK[1] if p==1 and second_cubic else None,gamma_anchor=anchor,**balAopts);A1,U1=V[:2];width=Z['shape'][p+1];nr=A1.n-A0.n
        if aq:
            for ghost,T,U in ((False,A0,U0),(True,A1,U1)):
                Ta,Ua=build_map(n,p,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projections,row_ghost=ghost,gamma_anchor=anchor);R0,R1=rows(Ta),rows(T)
                for i,(k,F0,b0) in enumerate(tags):
                    if k not in ('cube','tri') or d in F0 or not any((balA and j in KK[1]) or (partialA and j in KK[0]) for j in F0) or (cubic and all(j in KK[0] for j in F0)):continue
                    # The partial high relation needs the actual upper-room restriction.
                    restr=lambda U:{j:w for j,w in U.items() if not ghost or j<A0.n or (j-A0.n)%width<d}
                    assert restr(R0(Ua[i]))==restr(R1(U[i])),('A balance',ghost,tags[i]);A_balance_checks+=1
        if p==1 and trim_bulk:
            def vp(T,Z,h):return (N(T,Z[3,h,1])-N(T,Z[0,h,1])).x
            U0=[*U0,*[vp(A0,V0[2],h) for h in K]]
            U1=[*U1,*[vp(A1,V[2],h) for h in K]]
            assert len(U0)==len(U1)==len(tags)
        @cache
        def df(i):
            if i<0:return {p:-v for p,v in df(-i).items()}
            if i<=A0.n:return {}
            if i<=A1.n:return {i-A0.n-1:F(1)}
            k,x,y=A1.code[i]
            if k=='S':return {j:v*y for j,v in df(x).items()}
            return apply(dict(df(x)),df(y),F(1))
        H=System();F0={h:i for i,h in enumerate(K)}
        if p==0 and not clean:
            h=F0[3]*width
            for u in K:
                i=F0[u]*width
                D={h:F(1),h+2:F(-1)} if u==3 else {h+u:F(1),i+u:F(-1),i+2:F(1),h+2:F(-1)}
                assert H.add(D,{},('protected',u))[0]==1
        for i in J[p]:
            R={j:w for j,w in df(U1[i]).items() if (p==1 and full_B) or j%width<d};ans,pr=H.add(R,{i:F(-1)},tags[i]);assert ans==1,(p,tags[i],pr)
        X=H.solution(nr);aux=[sum((w*N(A0,U0[i]) for i,w in sorted(Q.items())),A0.zero) for Q in X]
        geo=[];R=rows(A0);aux2=[];prefix_checks=0
        if fast_here and p==0 and piA:
            J0=pi_A_formula(A0,U0,I,K,d,piA)
            aux2=[x for h in K for x in [*J0[h],*([A0.zero]*(width-d))]]
            for i,(V1,V2) in enumerate(zip(aux,aux2,strict=True)):
                X1a=R(V1.x);X2a=R(V2.x);assert X1a==X2a,(p,K,i);prefix_checks+=len(X1a)
        elif fast_here:
            Y={(i,j):N(A0,v) for (k,i,j),v in V0[2].items() if k==0};L=d-1;u=0 if p==0 else 1
            G=A0.zero if p==0 else -(Y[1,2]+Y[2,L]+Y[L,1])
            X0={h:Y[h,L]+Y[L,u] for h in K};X1={h:Y[u+1,h]+Y[u,u+1] for h in K}
            for h in K:
                for i in range(d):
                    if i==h:Fz=G+Y[u,h]+X0[h]
                    elif i==L:Fz=Y[h,d]+Y[d,u]-X0[h]
                    elif p==1 and (h,i)==(3,2):Fz=Y[u,h]+X0[h]
                    elif i==0 or (p==1 and i==1):Fz=Y[u,h]+X0[h]-Y[u+1,h]-Y[h,i]-Y[i,u+1]
                    elif i in K:Fz=G+X0[h]-Y[h,i]+X1[i]
                    else:Fz=X0[h]-Y[h,i]-Y[i,u]
                    aux2.append(Fz)
                aux2.extend([A0.zero]*(width-d))
            assert len(aux)==len(aux2)
            for i,(V1,V2) in enumerate(zip(aux,aux2,strict=True)):
                X1a=R(V1.x);X2a=R(V2.x);assert X1a==X2a,(p,K,i);prefix_checks+=len(X1a)
        for j,Y0 in enumerate(X):
            W={d*width+j%width:F(1)}
            for i,c in Y0.items():apply(W,R(U0[i]),c)
            geo.append(sum((w*A0.atom(i) for i,w in sorted(W.items())),A0.zero))
        if fast_full:
            aux2=complete_B_formula(A0,U0,I,K,d,tuple(KK[0]) if pi else None,trim_bulk);assert len(aux2)==len(aux)
            for i,(V1,V2) in enumerate(zip(aux,aux2,strict=True)):
                X1a=R(V1.x);X2a=R(V2.x);assert X1a==X2a,('full B formula',i,K);prefix_checks+=len(X1a)
        subst={}
        for j in range(nr):
            x=d*width+j%width+1;y=A0.n+j+1;v=A1.defs.get(('A',*sorted((x,y))))
            if v is not None:subst[v]=geo[j]
        @cache
        def transfer(i,g):
            if i<0:return -transfer(-i,g)
            if not i:return A0.zero
            if i<=A0.n:return A0.atom(i-1)
            if i<=A1.n:return (aux2 if g==2 else aux)[i-A0.n-1]
            if g==1 and i in subst:return subst[i]
            k,x,y=A1.code[i]
            return transfer(x,g)+transfer(y,g) if k=='A' else transfer(x,g)*y
        menu=[]
        for g,all_rows in product(range(3 if fast_here or fast_full else 2),(False,True)):
            o=tuple(transfer(U1[i],g).x if (all_rows or df(U1[i])) else U0[i] for i in support);cost=sum(live(A0,o)[1].values());menu.append((cost,g,all_rows,o))
        cc,g,all_rows,o=min(menu);check=0
        for i in J[p]:X0=R(transfer(U1[i],g).x);assert not X0,(tags[i],p);check+=1
        records.append(dict(leg=p,pivots=check,ghost_rows=len(K),fill=sum(len(q) for q in X),chosen=[g,all_rows],direct=cc,fill_signal_coefficient_checks=prefix_checks,recipes=[(i,j,k) for i,j,k,_ in menu]))
        if p==0 and cubic:Palette={q:transfer(v,g) for q,v in V[2].items()}
        if p==1 and second_cubic:PaletteB={q:transfer(v,g) for q,v in V[2].items()}
        TT.append(A0);OOOO.append(o)
    VC=build_map(n,2,S,Fill,P,Q,True,True,dead,tuned=True,external=True,project=projections,metadata_K=KK[1] if bulk_selected else None,balanced_cols=set(KK[0]) if balC else None,balance_cube_pivots=cube_pivots,balance_drops=(set(KK[0]) if cubic else set(),set(KK[1]) if second_cubic else set()) if balC else None)
    C,O=VC[:2];TT.append(C);OOOO.append(O);assert len(O)==len(support)
    balance_checks=0
    if balC:
        C0,O0=build_map(n,2,S,Fill,P,Q,True,True,dead,tuned=True,external=True,project=projections);X0,X1=rows(C0),rows(C)
        for i,(l,r) in enumerate(zip(O0,O,strict=True)):
            assert X0(l)==X1(r),('C balance',tags[support[i]]);balance_checks+=1
    if clean or square_full or pi:
        expanded=list(map(rows,TT));gone=[];recovered=[];live_indices=[]
        for j,V0 in enumerate(zip(*OOOO,strict=True)):
            h=tuple(p for p,q in enumerate(V0) if not expanded[p](q));u=tkey(tags[support[j]])
            if h:
                if target is None or u in target:gone.append((u,h))
                continue
            if target is not None and u not in target:recovered.append(u)
            live_indices.append(j)
        OOOO=[tuple(V[j] for j in live_indices) for V in OOOO];support=[support[j] for j in live_indices]
        print('standard comparator live difference' if not nominal else 'formula-only dependent cut zeros',len(recovered),'lost',len(gone),flush=True)
    else:gone=[];recovered=[]
    W=[F(-t if tags[i][0] in ('tri','cube') and d in tags[i][1] else 1) for i in support];qextra=0;pairchecks=0
    if cubic:OOOO,W,qextra,pairchecks,L0,ai=integrate_cubic(TT,OOOO,W,[tags[i] for i in support],tuple(KK[0]),Palette,set(KK[1]) if compactA else None,cube_pivots,set(KK[1]) if second_cubic else ())
    second={}
    if second_cubic:
        from E41_two_leg_arithmetic import apply_second
        OOOO,W,L0,second=apply_second(TT,OOOO,W,L0,tuple(KK[1]),PaletteB,E,cube_pivots)
        print('E41 B cubic arithmetic',second,flush=True)
    bulk={};bulk_rows=[{} for _ in range(3)]
    if bulk_selected:
        from B_selected_cube_bulk_compile import install as install_bulk, color_crop
        PaletteC=VC[2]
        if fused_color:TT,OOOO,Palette,PaletteB,PaletteC,c_phys=color_crop(TT,OOOO,Palette,PaletteB,PaletteC,(a,b,c_phys),d,KK[1])
        OOOO,W,L0,bulk_rows,bulk=install_bulk(TT,OOOO,W,L0,tuple(KK[1]),Palette,PaletteB,PaletteC,'--archive' in sys.argv,bulk_rect,trim_bulk,fused_color);print('selected cube bulk',bulk,flush=True)
    pair_path=next((x.split('=',1)[1] for x in sys.argv if x.startswith('--pairs=')),None);pair_meta={};assert not (pair_path and bulk_selected)
    if pair_path:
        from E39_pair_install import source_pair_relations,install
        current=[tags[i] for i in support];q=Path(pair_path)
        if clean:
            L=json.loads(q.read_text());lift=L['relations'];ratio_checks=0;digest=L['source_sha256']
        else:
            lift,ratio_checks,digest=source_pair_relations(q,Z['artifact'],TT,OOOO,current,tkey,E)
            (HERE/f'E39-B-PAIR-RAW-NORMALIZED-n{n}-k{len(KK[0])}l{len(KK[1])}.json').write_text(json.dumps(dict(relations=lift,source_sha256=digest,exact_source_factor_coefficients=ratio_checks),indent=2)+'\n')
        OOOO,W,pair_meta=install(TT,OOOO,W,current,lift,tkey,clean);pair_meta.update(exact_source_factor_coefficients=ratio_checks,certificate_sha256=digest)
        print('B pair patch',pair_meta,flush=True)
    archtags=L0 if cubic else tuple(tags[i] for i in support)
    best=None
    for K in ((False,False,False),(True,True,False),(True,True,True)):
        U,V=zip(*(gauge(X,y,k) for X,y,k in zip(TT,OOOO,K,strict=True)));D0,D1=[sum(live(T,O)[1].values()) for T,O in zip(TT[:2],U[:2])];X=[a*b*c*d for a,b,c,d in zip(W,*V,strict=True)]
        B,F0=synth(TT[2],U[2],X,'target');out=dict(live(B,F0)[1]);ell=D0+D1+sum(out.values());item=dict(linear=ell,scales=K,output_ops=out,direct=(D0,D1,ell+a*c_phys-len(W)-D0-D1))
        if best is None or ell<best[0]:best=(ell,U,B,F0,item)
    ell,U,B,F0,item=best;R=Random(519700+n);checks=0
    for trial in range(3):
        u=[F(R.randint(-3,4),R.randint(1,4)) for i in range(a*b)];v=[F(R.randint(-2,3),R.randint(1,3)) for i in range(b*c_phys)]
        z=[x*y for x,y in zip(TT[0].evaluate(u,U[0]),TT[1].evaluate(v,U[1]),strict=True)];Y=B.evaluate(z,F0)
        assert Y==[sum(u[i*b+j]*v[j*c_phys+l] for j in range(b)) for l in range(c_phys) for i in range(a)];checks+=len(Y)
    R=dict(shape=[a,b,c_phys],pre_color_crop_shape=Z['shape'],rank=len(W),full_B=full_B,square_full=square_full,pi_coupled=pi,pi_A=piA,balanced_C=balC,exact_C_factor_checks=balance_checks,balanced_A=balA,partial_balanced_A=partialA,compact_A_cubic=compactA,cube_pivots=cube_pivots,selected_bulk=bulk,trim_bulk=trim_bulk,fused_selected_color=fused_color,exact_A_factor_checks=A_balance_checks,fast=fast,prior_defect_axes=axes,clean_gamma=clean,clean_new_zero_tags=gone,clean_restored_tags=recovered,source_cert=cert_name,formula_only=nominal,source_archive=Z['artifact'],source_sha256=Z['sha256_uncompressed'],linear=ell,cutlists=KK,
           appended_cubic_pivots=qextra,second_cubic_meta=second,independent_cubic_pair_checks=pairchecks,pair_install=pair_meta,exact_output_checks=checks,selected=item,physical_compilation_records=records,seconds=time.monotonic()-start)
    if '--archive' in sys.argv:
        assert not pair_path and len(archtags)==len(W)
        name=f'{a}x{b}x{c_phys}_m{len(W)}_Q_E40'+('-pi' if pi else '')+('-piA-'+piA if piA else '')+('-clean' if clean else '')+('-cube-pivots' if cube_pivots else '')+('-selected-bulk' if bulk_selected else '')+('-rect12' if bulk_rect else '')+('-trim' if trim_bulk else '')+('-color-crop' if fused_color else '')+'.txt.gz';h=hashlib.sha256();F0=[rows(C) for C in TT]
        with gzip.GzipFile(filename=str(HERE/name),mode='wb',mtime=0,compresslevel=5) as f:
            def put(q):f.write(q);h.update(q)
            put(f'FMMQ1 {a} {b} {c_phys} {len(W)}\n'.encode())
            for w,Q0 in zip(W,zip(*OOOO,strict=True),strict=True):
                full=[]
                for p,(i,R0) in enumerate(zip(Q0,F0,strict=True)):
                    J0=bulk_rows[p][i] if i in bulk_rows[p] else R0(i);assert J0
                    h0=lcm(*(x.denominator for x in J0.values()));A1=[(j,int(h0*x)) for j,x in sorted(J0.items())];g0=gcd(*(x for j,x in A1));w*=F(g0,h0);full.extend((len(A1),*(h for j,x in A1 for h in (j,x//g0))))
                put((' '.join(map(str,(w.numerator,w.denominator,*full)))+'\n').encode())
        R.update(archive=name,sha256_uncompressed=h.hexdigest());(HERE/(name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(archtags)+'\n')
    (HERE/(f'E39-DOUBLE-AB-ARITHMETIC-n{n}-k{len(KK[0])}l{len(KK[1])}'+('-triple' if len(axes)==3 else '')+('-full-B' if full_B else '')+('-square-full-prices' if square_full else '')+('-clean' if clean else '')+('-cubic' if cubic else '')+('-two-leg' if second_cubic else '')+('-fast' if fast else '')+('-pairs' if pair_path else '')+('-pi' if pi else '')+('-piA-'+piA if piA else '')+('-balanced-C' if balC else '')+('-balanced-A' if balA else '')+('-partial-A' if partialA else '')+('-compact-A-cubic' if compactA else '')+('-cube-pivots' if cube_pivots else '')+('-selected-bulk' if bulk_selected else '')+('-rect12' if bulk_rect else '')+('-trim' if trim_bulk else '')+('-color-crop' if fused_color else '')+'.json')).write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items() if k!='physical_compilation_records'},flush=True)
if __name__=='__main__':
    j=sys.argv[1]
    if j=='--uniform-cuts':
        n=int(sys.argv[2]);KA,KB=[list(map(int,x.split(','))) for x in sys.argv[3:5]];c=(n,KA,KB)
    else:c=Path(j)
    run(c,'--cubic' in sys.argv,'--clean' in sys.argv,'--fast' in sys.argv,'--square-full' in sys.argv,'--second-cubic' in sys.argv,'--pi' in sys.argv,next((x.split('=',1)[1] for x in sys.argv if x.startswith('--pi-A=')),None),'--balanced-C' in sys.argv,'--balanced-A' in sys.argv,'--partial-A' in sys.argv,'--compact-A-cubic' in sys.argv,'--cube-pivots' in sys.argv,'--bulk-selected' in sys.argv,'--bulk-inner-rect' in sys.argv,'--bulk-trim' in sys.argv,'--bulk-color-crop' in sys.argv)
