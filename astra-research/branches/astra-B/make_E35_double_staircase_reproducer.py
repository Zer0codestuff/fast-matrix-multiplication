"""Developer generator for simultaneous E35 A and B suffix staircase masks."""
from pathlib import Path
P=Path(__file__).resolve().parent
s=(P/'materialize_E35_one_defect_three_rectangles.py').read_text()
s=s.replace('1<=ta<d and 1<=wa<=X','0<=ta<d and 0<=wa<=X').replace('steps[0]==wa and 0<steps[-1]<=X','(not steps or (steps[0]==wa and 0<steps[-1]<=X))')
s=s.replace('hA=[L]+I[:ta-1]','hA=([L]+I[:ta-1]) if ta else []')
s=s.replace('import schedule','import schedule,B_schedule')
s=s.replace('sparse=False,steps=None','sparse=False,steps=None,bsteps=None')
s=s.replace('assert 0<=wb_small<=wb and (not wb or wb_small>0)','assert 0<=wb_small<=wb and (not wb or wb_small>0)\n    bsteps=tuple([s]*wb_small+[0]*(wb-wb_small) if bsteps is None else bsteps);assert len(bsteps)==wb and all(0<=w<=d for w in bsteps) and all(a>=b for a,b in zip(bsteps,bsteps[1:])) and (not bsteps or bsteps[0]==s)')
a=s.index('    m=min(wb_small,d-2)')
b=s.index('    def dr(A):',a)
s=s[:a]+'''    Bopt,active_stars,slots,special=B_schedule(bsteps,d);hcount=len(active_stars)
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
'''+s[b:]
s=s.replace("additional_weak_cohort=extra", "additional_weak_cohort=extra,B_boundary19=Ts").replace("set(Ra+d0+Rb0+extra)","set(Ra+d0+Rb0+extra+Ts)").replace("dropped=gone,archive", "dropped=gone,guaranteed=r-len(set(Ra+d0+Rb0+extra+Ts)),archive")
s=s.replace('((i==X and j in JB)or(i in RB and j in small))','(i,j) in BHset')
s=s.replace("B_holes=sorted({X*n+j for j in JB}|{i*n+j for i in RB for j in small})","B_holes=sorted(i*n+j for i,j in BHset)")
s=s.replace('three-rectangle-s{s}', 'double-staircase-s{s}').replace("-B{wb}-C{wc}","-B{wb}-{'_'.join(map(str,bsteps))}-C{wc}")
s=s.replace("s.startswith('--A-steps=')),None))", "s.startswith('--A-steps=')),None),bsteps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--B-steps=')),None))")
(P/'materialize_E35_one_defect_double_staircase.py').write_text(s)
