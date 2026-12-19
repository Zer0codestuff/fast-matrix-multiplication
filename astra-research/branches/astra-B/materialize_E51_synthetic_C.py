"""Reconstruct raw odd trace with a changed synthetic output column, then both certified reductions."""
from pathlib import Path
from fractions import Fraction as F
from random import Random
from itertools import product
from math import comb
import sys,time,gzip,hashlib,json
from functools import cache
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,trace,N,Tape,System
from compile_E51_arithmetic import reverse_gap_formula,multishear,integrate_cubic,full_portfolio
from E37_odd_deleted_row_fill import tkey
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from install_E51_column_aggregate import aggregate_tape,normalize
from optimize_E35_odd_adjoint import gauge
from e20_lane_adjoint import synth
from evaluate_mod_fmm import live
HERE=Path(__file__).resolve().parent

def exchange_A(A0,A1,V0,V1,I,tags,X,K,d,target,variant,representation="direct"):
    """Solve all changes simultaneously in independent old-pivot coordinates."""
    piv,_=full_portfolio(d,K,True,True,True);Kp=[I[tkey(q)]for q in piv];g=len(Kp);T=Tape(g);Z=[0]*len(tags)
    for i,j in enumerate(Kp):Z[j]=-T.atom(i).x
    Xghost=reverse_gap_formula(T,Z,I,K,d,True);R0=rows(T);coeff=[R0(x.x)for x in Xghost]
    ev=transfer(A0,A1,X);RA=rows(A0)
    def comp(Y,Z,s):
        for j,q in Z.items():
            w=Y.get(j,F(0))+s*q
            if w:Y[j]=w
            else:Y.pop(j,None)
        return Y
    @cache
    def df(i):
        if i<0:return {v:-w for v,w in df(-i).items()}
        if i<=A0.n:return {}
        if i<=A1.n:return coeff[i-A0.n-1]
        op,u,v=A1.code[i]
        return {k:z*v for k,z in df(u).items()} if op=='S' else comp(dict(df(u)),df(v),F(1))
    for j,k in enumerate(Kp):assert df(V1[k])=={j:F(1)},(tags[k],df(V1[k]))
    swap={};result=[];targets=(target,) if isinstance(target,int) else tuple(target)
    if variant in ('outgoing','full','alt','final','bond'):
        for target in targets:
            for j in range(d):
                if j in K or j==1:continue
                swap[('edge',(target,j),0)]=('edge',(target,j),4)
    if variant in ('full','alt','final','bond'):
        for h in K:
            if h in targets:continue
            swap[tkey(('cube',(2,h,0),0))]=('edge',(h,0),4)
            swap[('edge',(h,d-1),0)]=('edge',(h,d-1),3)
    if variant in ('final','bond'):
        for target in targets:swap[('edge',(target,1),0)]=('edge',(1,target),8)
    if variant=='alt':
        swap[('edge',(target,1),0)]=('edge',(target,1),3)
    assert set(swap)<=set(piv); assert len(set(swap.values()))==len(swap)
    H=System();signals=[];orig=[]
    for i,t0 in enumerate(piv):
        q=I[tkey(swap.get(t0,t0))];u=ev(V1[q]);value=RA(u.x)
        assert not value if t0 not in swap else value
        if representation in ("reuse","mixed"):
            if value:orhs={len(signals):F(-1)};signals.append(u);orig.append(value)
            else:orhs={}
        else:orhs={k:-v for k,v in value.items()}
        rc,why=H.add(df(V1[q]),orhs,t0);assert rc==1,(t0,swap.get(t0),rc,why)
    R=H.solution(g);Y0=[]
    for r,W in zip(coeff,X,strict=True):
        L={}
        for i,z in r.items():comp(L,R[i],z)
        if representation=="direct":
            expr=sum((c*A0.atom(j)for j,c in L.items()),A0.zero)
        else:
            expr=sum((c*signals[j]for j,c in L.items()),A0.zero)
            if representation=="mixed":
                rex={}
                for j,c in L.items():comp(rex,orig[j],c)
                compact=sum((c*A0.atom(j)for j,c in sorted(rex.items())),A0.zero)
                assert RA(expr.x)==RA(compact.x)
                if len(rex)<=max(3,3*len(L)):expr=compact
        Y0.append(W+expr)
    ev2=transfer(A0,A1,Y0)
    for p0,t0 in zip(Kp,piv,strict=True):assert not RA(ev2(V1[I[tkey(swap.get(t0,t0))]]).x)
    return Y0,list(swap.items())

def rebuild(T,F):
    @cache
    def read(i):
        if i<0:return -read(-i)
        if i<=T.n:return F[i]
        p,u,v=T.code[i]
        return read(u)+read(v) if p=='A' else read(u)*v
    return read

def run(n,K,path=1,formula=False,variant=None,strong=False,reuse="direct",bond=None):
    start=time.monotonic();d=n//2;a=2*d-len(K);t=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False);_,proj,_,_=multishear(n,K)
    tags=tuple((k,w,h) for f,T in trace(M,d) for k,w,h in T);I={tkey(t):i for i,t in enumerate(tags)}
    build=lambda p,**kw:build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
    A0,V0=build(0);A1,V1,PA=build(0,row_ghost=True,metadata_K=tuple(range(d+1)));X=reverse_gap_formula(A0,V0,I,K,d,True)
    targets=(path,) if bond is None else (path,*bond)
    if variant:X,swaps=exchange_A(A0,A1,V0,V1,I,tags,X,K,d,targets,variant,reuse)
    else:swaps=[]
    ev=transfer(A0,A1,X);A=tuple(ev(v).x for v in V1);MA={q:ev(v) for q,v in PA.items()}
    B0,B=build(1);C0,_=build(2);C1,V1,CP=build(2,synthetic_column_ghost=True,metadata_K=tuple(range(d+1)),metadata_diagonal=True)
    if formula:
        h=int(path);assert h in K;Y=[C0.zero]*n;Y[-1]=-C0.atom((2*d)*a+h)-C0.atom((2*d)*a+d-1)
        r=M.lita_odd_rank(n)-2*d*d-6*d-len(K)*(8*d+len(K))-2*comb(len(K),3)-2-len(K)
        q=dict(score=r,vs_reference=-1,extra_dead=d+1,old_reopened=d)
    else:
        data=json.loads((HERE/f'B-E51-SYNTHETIC-C-n{n}-k{len(K)}.json').read_text());q=next(t for t in data['trials']if t['path']==path)
        Y=[sum((F(v)*C0.atom(j) for j,v in z),C0.zero)for z in q['fill']];assert len(Y)==n
    cv=transfer(C0,C1,Y);C=tuple(cv(v).x for v in V1);W=[];L=[];TT=A0,B0,C0;Z=[[],[],[]]
    guardA=guardC=0
    if strong:
        RA,RC=rows(A0),rows(C0)
        high={(i,j)for i,j in product(K,range(d))if i!=j and not RA((MA[2,i,j]+MA[3,i,j]).x)}
        GA,VA=build(0,row_ghost=True,high_balance_arcs=high,balance_exclude=set(K));tr=transfer(A0,GA,X)
        DA=tuple(tr(v).x for v in VA)
        GC,VC=build(2,synthetic_column_ghost=True,balanced_cols=set(K),balance_cube_pivots=True,balance_drops=(set(K),set()));tr=transfer(C0,GC,Y)
        DC=tuple(tr(v).x for v in VC)
        for u,v,w in zip(A,DA,tags,strict=True):
            if w[0] in ('tri','cube') and d not in w[1]:
                assert RA(u)==RA(v),('A palette',w);guardA+=1
        for u,v,w in zip(C,DC,tags,strict=True):
            if w[0] in ('tri','cube') and d not in w[1] and not (w[0]=='cube' and w[2]==1 and all(i in K for i in w[1])):
                assert RC(u)==RC(v),('C palette',w);guardC+=1
        A,C=DA,DC
        print('exact balanced palette checks A/C',guardA,guardC,'A selected high arcs',len(high),flush=True)

    if bond is not None:
        assert variant=='bond' and len(set(targets))==len(targets) and set(targets)<=set(K)
        TA=Tape(A0.n);TC=Tape(C0.n)
        b0=targets[-1];cuts=targets[:-1]
        Amap=[TA.zero]+[TA.atom(i)-sum((TA.atom(h*n+i%n)for h in cuts),TA.zero)if i//n==b0 else TA.atom(i)for i in range(A0.n)]
        holes={(n-1)*a+h for h in cuts}
        Cmap=[TC.zero]
        for i in range(C0.n):
            if i%a in cuts:
                Cmap.append(TC.atom(i//a*a+b0)+(TC.zero if i in holes else TC.atom(i)))
            else:Cmap.append(TC.atom(i))
        ar=rebuild(A0,Amap);cr=rebuild(C0,Cmap)
        A=tuple(ar(i).x for i in A);C=tuple(cr(i).x for i in C);MA={q:ar(v.x)for q,v in MA.items()}
        cv0=cv;cv=lambda i:cr(cv0(i).x)
        A0,C0=TA,TC;TT=A0,B0,C0
    else:holes=set()
    rg=Random(519700+n);p=65521
    def fingerprint(T):
        U=[0,*[rg.randrange(p) for _ in range(T.n)]];r=lambda k:U[k] if k>=0 else -U[-k]
        for k,a,b in T.code[T.n+1:]:U.append((r(a)+r(b)if k=='A'else r(a)*b.numerator*pow(b.denominator,-1,p))%p)
        return U
    pats=tuple(map(fingerprint,TT));rr=tuple(map(rows,TT))
    for h,qs in zip(tags,zip(A,B,C,strict=True),strict=True):
        if not all(pat[abs(x)] or r(x) for r,pat,x in zip(rr,pats,qs,strict=True)):continue
        L.append(h);W.append(F(-t if h[0] in ('tri','cube') and d in h[1] else 1))
        for z,v in zip(Z,qs):z.append(v)
    print('raw product rank exactly',len(L),'before cubic/weighted',flush=True)
    print('swap candidates',len(swaps),'raw improvement',q['score']+2*comb(len(K),3)+len(K)-len(L),flush=True)
    if not variant:assert len(L)==q['score']+2*comb(len(K),3)+len(K)
    for i,j in product(range(d),K):
        for x,y in ((0,1),(2,3)):assert not rr[2]((cv(CP[x,i,j])+cv(CP[y,i,j])).x),('selected C color',i,j,x)
    oo,W,lost,pair_audit,L,arith=integrate_cubic(TT,Z,W,L,K,MA,set(),True)
    oo,W,L,col=aggregate_tape(TT,oo,W,L,K,d,MA,'--aggregate-opt' in sys.argv)
    keep=[i for i,qq in enumerate(zip(*oo,strict=True)) if all(r(x) for r,x in zip(rr,qq,strict=True))]
    W=[W[i] for i in keep];L=[L[i]for i in keep];oo=[tuple(z[i]for i in keep)for z in oo]
    if not variant:assert len(L)==q['score']
    if bond is not None:assert len(L)<=q['score']-(d+len(K)-2)-len(bond)*(2*d-len(K)-1),(len(L),q['score'],d,targets)
    best=None
    for sc in ((False,False,False),(True,True,False),(True,True,True)):
        U,g=zip(*(gauge(T,R,y) for T,R,y in zip(TT,oo,sc,strict=True)));w0=[w*x*y*z for w,x,y,z in zip(W,*g,strict=True)];Mout,V=synth(TT[2],U[2],w0,'target',holes)
        P0=[sum(live(T,O)[1].values())for T,O in zip((A0,B0,Mout),(*U[:2],V),strict=True)];u=(sum(P0),sc,P0,U,Mout,V)
        if best is None or u[:2]<best[:2]:best=u
    ell,sc,ops,U,Mout,V=best
    for _ in range(3):
        x=[F(rg.randint(-4,4),rg.randint(1,3))for _ in range(a*n)];y=[F(rg.randint(-4,4),rg.randint(1,3))for _ in range(n*n)]
        z=[u*v for u,v in zip(A0.evaluate(x,U[0]),B0.evaluate(y,U[1]),strict=True)]
        assert Mout.evaluate(z,V)==[sum(x[i*n+j]*y[j*n+k]for j in range(n))if k*a+i not in holes else F(0) for k in range(n)for i in range(a)]
    orientation=[]
    if '--orient' in sys.argv:
        shape=(a,n,n);rank=len(W)
        for outp in range(3):
            pr,st=(outp+1)%3,(outp+2)%3;best0=None
            for sc0 in ((False,False,False),(True,True,False),(True,False,True),(False,True,True),(True,True,True)):
                P0,Q0=zip(*(gauge(T,R,y)for T,R,y in zip(TT,oo,sc0,strict=True)));wg=[w*x*y*z for w,x,y,z in zip(W,*Q0,strict=True)]
                Fo,FoV=synth(TT[outp],P0[outp],wg,'target',holes if outp==2 else ());N0=[sum(live(T,O)[1].values())for T,O in ((TT[pr],P0[pr]),(TT[st],P0[st]),(Fo,FoV))]
                if best0 is None or sum(N0)<best0[0]:best0=(sum(N0),sc0,N0,P0,Fo,FoV)
            l0,sc0,N0,P0,Fo,FoV=best0
            x=[F(rg.randint(-4,4),rg.randint(1,3))for _ in range(TT[pr].n)];y=[F(rg.randint(-4,4),rg.randint(1,3))for _ in range(TT[st].n)]
            z=[u*v for u,v in zip(TT[pr].evaluate(x,P0[pr]),TT[st].evaluate(y,P0[st]),strict=True)]
            X=[sum(x[j*shape[st]+k]*y[k*shape[outp]+i]for k in range(shape[st]))for i in range(shape[outp])for j in range(shape[pr])]
            assert Fo.evaluate(z,FoV)==X
            orientation.append(dict(output_phase=outp,native_shape=[shape[pr],shape[st],shape[outp]],linear=l0,normalized_linear=l0+TT[outp].n,direct=[N0[0],N0[1],N0[2]+TT[outp].n-rank],exact_outputs=len(X),scales=sc0))
        print('exact oriented arithmetic',orientation,flush=True)
    name=f'{a}x{n}x{n}_m{len(L)}_Q_B-E51-synthetic-C-ghost-{path}'+('-'+variant if variant else '')+('-structured' if strong else '')+('' if reuse=='direct' else '-'+reuse)+('-anchor-opt' if '--aggregate-opt' in sys.argv else '')+(('-C-hole-bond'+'-'.join(map(str,targets)))if bond is not None else '')+'.txt.gz';h=hashlib.sha256()
    tmp=HERE/(name+'.part');target=HERE/name
    with open(tmp,'wb') as physical,gzip.GzipFile(filename='',fileobj=physical,mode='wb',mtime=0,compresslevel=5) as w:
        def put(q):w.write(q);h.update(q)
        put(f'FMMQ1 {a} {n} {n} {len(L)}\n'.encode())
        for w0,V in zip(W,zip(*oo,strict=True),strict=True):
            S=[]
            for r,z in zip(rr,V,strict=True):
                c,U=normalize(r(z));assert c;w0*=c;S.extend([len(U),*(u for t in U for u in t)])
            put((' '.join(map(str,[w0.numerator,w0.denominator,*S]))+'\n').encode())
    tmp.replace(target)
    (HERE/(name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(L)+'\n')
    doc=dict(shape=[a,n,n],cutset=K,rank=len(L),linear=ell,linears_by_phase=ops,scales=sc,score_vs_baseline=len(L)-q['score']+q['vs_reference'],A_simultaneous_swaps=swaps,extra_zeros=q.get('extra_dead'),reopen=q.get('old_reopened'),exact_pair=pair_audit,cubic=lost,column_aggregate=col,direct_dense=3*a*n,exact_A_palette=guardA,exact_C_palette=guardC,A_ghost_representation=reuse,orientation_results=orientation,C_holes=sorted(holes),bond_secondary=bond,archive=name,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-start)
    (HERE/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(doc,indent=2)+'\n');print(doc,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3])if len(sys.argv)>3 else 1,'--formula' in sys.argv,next((w.split('=',1)[1]for w in sys.argv if w.startswith('--A-exchange=')),None),'--structured' in sys.argv,next((w.split('=',1)[1]for w in sys.argv if w.startswith('--reuse=')),'direct'),next((tuple(map(int,w.split('=',1)[1].split(',')))for w in sys.argv if w.startswith('--bond=')),None))
