"""One-defect E35 triple coupled staircase with new C lower star rows."""
from pathlib import Path
P=Path(__file__).resolve().parent
s=(P/'materialize_E35_one_defect_double_staircase.py').read_text()
s=s.replace('1<=ta<d and 1<=wa<=X','0<=ta<d and 0<=wa<=X').replace('steps[0]==wa and 0<steps[-1]<=X','(not steps or (steps[0]==wa and 0<steps[-1]<=X))')
s=s.replace('sparse=False,steps=None,bsteps=None','sparse=False,steps=None,bsteps=None,cs=0,cu=0,paired=False,short_units=False,include_L=False,include_2=False,anchor_C=False')
s=s.replace('def key(q):', 'def key(q):',1)
s=s.replace('L=d-1;I=', 'alllower=(wa==wb==0 and wc==cu==d);assert not anchor_C or alllower\n    assert d>=5 and not sparse and 1<=cs<=d-3+int(include_L)+int(include_2) and (alllower or (1<=cu<=d-2 and 2*cu+2<=wc<=2*d) or (ta==0 and 1<=cu<=d-1 and 2*cu<=wc<=2*d))\n    free_short=(ta==0 and not alllower and 2*cu+2>wc)\n    L=d-1;I=',1)
s=s.replace('hA=[L]+I[:ta-1]', 'hA=([L]+I[:ta-1]) if ta else []')
s=s.replace('tail=iter(h for h in range(d)if h not in rx.values())', 'tail=iter(h for h in (([j for j in range(1,L)if j!=2]+[2,0,L]) if free_short else sorted(range(d),key=lambda j:(j in (0,2,L),j)))if h not in rx.values())')
s=s.replace('opt,st,slots=schedule(steps,d,ta)','opt,st,slots=schedule([max(0,w-cu)for w in steps],d,ta)')
a=s.index('    al=[((i,1)'); b=s.index('    order1=',a)
s=s[:a]+'''    al=[((i,1),(L,1))if i<L else ((L,1),)for i in order0]
    lower_labels=list(range(d))if alllower else order0[:cu] if free_short else sorted((h for h in order0[:min(d,wc-cu)]if 1<=h<L),key=lambda h:h==2)[:cu];assert len(lower_labels)==cu
    eligible=[h for h in range(1,L)if h!=2]+([L]if include_L else [])+([2]if include_2 else [])
    lc=[h for h in eligible if h in lower_labels]+[h for h in eligible if h not in lower_labels] if include_L or include_2 else [h for h in lower_labels if h!=2 and 1<=h<L]+[h for h in range(1,L)if h!=2 and h not in lower_labels]
    Cstars=lc[:cs];assert len(Cstars)==cs
    if short_units:
        assert ta==1 and wa==wc and L in order0[:wc-cu]
        al=[((i,1),)if j<wc-cu else al[j]for j,i in enumerate(order0)]
    lower_first=[((d+i,1),)for i in lower_labels]
    lower_extra=[((d+i,1),)for i in range(d)if i not in lower_labels]
    short_basis=lower_first+al+lower_extra
    JA=tuple(range(X-wa,X));JC=tuple(range(X-wc,X));KA=tuple(range(n-ta,n));RB=tuple(range(n-s-1,n))
    G0,Z0,dG0=basis(X,tuple(reversed(range(X))),short_basis)
    H0=Echelon()
    for v in short_basis[:wc]:H0.add(v)
    d0=[i for v,Ix in R0.items()if not H0.reduce(v)for i in Ix]
    assert len(d0)>=(d if alllower else d*(wc+int(wc==X))),(len(d0),wc,d)
'''+s[b:]
a=s.index('    Bopt,active_stars,slots,special='); b=s.index('    def dr(A):',a)
s=s[:a]+'''    survivors=[j for j in range(wb)if not 1<=j<=cs]
    Bopt,act,slots,spec=B_schedule([bsteps[j]for j in survivors],d)
    active_stars=[survivors[j]for j in act];special=None if spec is None else survivors[spec]
    def F0(tag):return factor(U[ind[tag]][1][1],n)
    def F2(tag):return factor(U[ind[tag]][1][2],X)
    rC={h:((d,1),(d+h,-1))if h<L else ((d,1),)for h in Cstars}
    rho=[F0(('vert',(i,),0))[0]for i in range(d)]
    js={i for i in slots if i is not None};relabel={k:i for i,k in enumerate(sorted(js))};available=iter(I[len(js):d-2]);H=[I[relabel[v]]if v is not None else next(available)for v in slots]
    RBL=[set(range(n-w-1,n)) for w in bsteps]
    Bindex={h:F0(('column',(h,0 if h else 1),2))[1]for h in H}
    placed={j:Bindex[h]for j,h in zip(active_stars,H,strict=True)}
    bc={h:F0(('column',(h,0),5))[1]for h in Cstars}
    placed.update((j,bc[h])for j,h in enumerate(Cstars,1)if j<wb)
    external={bc[h]for j,h in enumerate(Cstars,1)if j>=wb}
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
    assert len(extra)+len(Ts)>=Bopt
    Cex=[]
    for j,h in enumerate(Cstars,1):
        tags=[('edge',(h,i),q)for i in range(d)if i!=h for q in (1,4)]+[('vert',(h,),2),('vert',(h,),4),('boundary',(h,),16)]
        if j>=wb:tags.extend(('column',(h,i),5)for i in range(d+1)if i!=h)
        for t in tags:
            if t==('edge',(2,3),4):assert include_2 and t not in ind;continue
            i=ind[t];left,right=F2(t);assert left==rC[h],(t,left,rC[h])
            if support(Z0,right)<=set(range(X-cu,X)):Cex.append(i)
    assert len(Cex)==(cs*(3*d+1)if alllower else cu*(cs+len(set(Cstars)&set(lower_labels)))+sum(cu-int(h in lower_labels)for j,h in enumerate(Cstars,1)if j>=wb))-int(2 in Cstars and {2,3}<=set(lower_labels)),(len(Cex),cu,cs)
    C0ex=[]
    if anchor_C:
        C0tags=[('edge',(0,i),6)for i in range(1,d)]+[('vert',(0,),1),('vert',(0,),5),('boundary',(0,),20)]+[('column',(0,i),2)for i in range(1,d+1)]
        for tag in C0tags:
            j=ind[tag];u,v=F2(tag);assert u==((0,1),) and all(i>=d for i,x in v)
            C0ex.append(j)
        assert len(C0ex)==2*d+2
        rC[-1]=((0,1),)
    Rb0=[i for v in B2 for i in R2[v]]
    blocks=[Ra,Rb0,d0,extra,Ts,Cex,C0ex];assert len(set(sum(blocks,[])))==sum(map(len,blocks))
    def dot(u,v):return sum(dict(u).get(i,0)*w for i,w in v)
    def add(u,v,m):
        Sx=dict(u)
        for i,z in v:Sx[i]=Sx.get(i,0)+m*z
        return tuple(sorted((i,zz)for i,zz in Sx.items()if zz))
    p=B2[0] if wb else long;px=dict(p)[X];assert all(not dot(p,W)for W in rC.values())
    def cleanX(v):return add(v,p,-F(dict(v).get(X,0),px))
    pivots={h:cleanX(add(bc[h],alpha_pair[h],-1)if paired and alpha_pair[h]in B2 and bc[h]in B2 else bc[h])for h in Cstars}
    if anchor_C:pivots[-1]=((0,1),)
    for h,k in product(Cstars,repeat=2):assert bool(dot(pivots[h],rC[k]))==(h==k)
    def clean(v):
        v=cleanX(v)
        for h,W in rC.items():v=add(v,pivots[h],-F(dot(v,W),dot(pivots[h],W)))
        return v
    GV=[p]+[pivots[Cstars[j-1]]if j<=cs else clean(B2[j])for j in range(1,max(wb,cs+1))]+([pivots[-1]]if anchor_C else [])
    ER=Echelon();assert all(ER.add(v)for v in GV)
    for j in range(n):
        v=clean(((j,1),))
        if ER.add(v):GV.append(v)
    assert len(GV)==n
    G2,Z2,dG2=basis(n,tuple(range(X,-1,-1)),GV)
    assert all(G2[X][i]==(px if i==X else 0)for i in range(n))
    for j,h in enumerate(Cstars,1):assert support(tr(G2),rC[h])=={X-j}
    if anchor_C:assert support(tr(G2),rC[-1])=={X-cs-1}
    for j in (*active_stars, *((special,)if special is not None else ())):assert support(Z2,B2[j])<={X,X-j}
    BHset={(i,X-j)for j,R in enumerate(RBL)for i in R}
    CHset={(X,j)for j in JC}|{(X-i,j)for i in range(1,cs+1+int(anchor_C))for j in range(X-cu,X)}
'''+s[b:]
s=s.replace('or(leg==2 and i==X and j in JC)','or(leg==2 and (i,j) in CHset)')
s=s.replace('Ra+d0+Rb0+extra+Ts','Ra+d0+Rb0+extra+Ts+Cex+C0ex').replace('C_holes=[X*X+j for j in JC],B_cohort=Rb0,C_cohort=d0','C_holes=sorted(i*X+j for i,j in CHset),B_cohort=Rb0,C_cohort=d0,C_lower_extra=Cex,C_anchor_extra=C0ex')
s=s.replace('double-staircase-s{s}','triple-staircase-s{s}').replace('-C{wc}{','-C{wc}x{cs}x{cu}{chr(45)+chr(112)+chr(97)+chr(105)+chr(114) if paired else chr(0)[:0]}{chr(45)+chr(117)+chr(110)+chr(105)+chr(116) if short_units else chr(0)[:0]}{chr(45)+chr(97)+chr(108)+chr(108)+chr(114)+chr(111)+chr(119) if include_2 else chr(45)+chr(101)+chr(100)+chr(103)+chr(101)+chr(76) if include_L else chr(0)[:0]}{chr(45)+chr(97)+chr(110)+chr(99) if anchor_C else chr(0)[:0]}{')
s=s.replace('from pathlib import Path\nfrom E35','from pathlib import Path\nfrom itertools import product\nfrom E35')
s=s.replace("s.startswith('--B-steps=')),None))", "s.startswith('--B-steps=')),None),cs=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--C-s=')),0),cu=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--C-u=')),0),paired='--paired' in sys.argv,short_units='--short-units' in sys.argv,include_L='--include-L' in sys.argv,include_2='--include-2' in sys.argv,anchor_C='--anchor-C' in sys.argv)")
s=s.replace('tuple((j,v)for j,v in enumerate(W)if v)', 'tuple((j,int(v)if v.denominator==1 else v)for j,v in enumerate(W)if v)').replace('m=S[v];B=defaultdict(F)','m=S[v];B=defaultdict(int)')
(P/'materialize_E35_one_defect_C_lower_staircase.py').write_text(s)
