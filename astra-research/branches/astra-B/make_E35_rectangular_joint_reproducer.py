"""Developer generator for single-defect dual-rectangle reproducer."""
from pathlib import Path
P=Path(__file__).resolve().parent
s=(P/'materialize_E35_one_defect_three_nested.py').read_text()
s=s.replace('jointly nest A, B and C cohort freedoms','jointly pack rectangular A and B cohorts with a strong C tail')
s=s.replace('wb_small=None,sparse=False','wb_small=None,ta=1,sparse=False,steps=None')
s=s.replace('from pathlib import Path\nfrom fractions', 'from pathlib import Path\nfrom E35_staircase_A_cohort_optimality import schedule\nfrom fractions')
s=s.replace('1<=s<=d and wb>=1 and 1<=wa<=X and wc>=1','0<=s<=d and 1<=ta<d and 1<=wa<=X')
s=s.replace('wb+wc>0 and ','').replace('assert 1<=wb_small<=wb','assert 0<=wb_small<=wb and (not wb or wb_small>0)')
a=s.index('    # Short axis')
b=s.index('    I=[[F(i==j)',a)
s=s[:a]+'''    # Label the physical inner suffix with I.  A's t_A columns need g_h
    # for t_A stars; B's s extra rows need the same coordinate basis for
    # independent rho_i.  Use the nonsingular sparse basis g_L=e_L+e_X,
    # g_h-g_L=e_h, h<L, whose e_X row is still a pure coordinate.
    L=d-1;I=[i for i in range(L)if i!=3]+[3]
    hA=[L]+I[:ta-1];steps=tuple([wa]*ta if steps is None else steps)
    assert len(steps)==ta and all(u>=v for u,v in zip(steps,steps[1:])) and steps[0]==wa and 0<steps[-1]<=X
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
    m=min(wb_small,d-2) if s else 0;H=I[:m];Ids=(I+[L])[:s]
    def F0(tag):return factor(U[ind[tag]][1][1],n)
    rho=[F0(('vert',(i,),0))[0]for i in range(d)]
    for i in Ids:assert support(tr(G1),rho[i])<=set(RB)
    chosen=[F0(('column',(h,0 if h else 1),2))[1]for h in H]
    assert len(set(chosen))==m and all(q in R2 for q in chosen)
    ext=[];H1=Echelon()
    for v in chosen:assert H1.add(v)
    for v in sorted(R2,key=lambda v:(not bool(dict(v).get(X)),key(v))):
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
            if support(tr(G1),left)<=set(RB):extra.append(i)
    assert len(set(extra))==len(extra)>=m*s+s*min(m,s)+m*int(s==d),(len(extra),m,s)
    Rb0=[i for u in B2 for i in R2[u]]
    assert len(Rb0)==d*wb and not set(d0)&(set(Rb0)|set(extra)) and not set(extra)&set(Rb0)
'''+s[b:]
s=s.replace('JB=();G2','JB=();small=();G2')
s=s.replace('i in JA and j==X','(i,j) in AHset').replace('A_holes=[i*n+X for i in JA]','A_holes=sorted(i*n+j for i,j in AHset)').replace('three-nested-s{s}-A{wa}', 'three-rectangle-s{s}-A{wa}x{ta}{chr(45)+chr(95).join(map(str,steps)) if len(set(steps))>1 else chr(0)[:0]}')
s=s.replace("None),sparse='--sparse'", "None),ta=next((int(s.split('=',1)[1])for s in sys.argv if s.startswith('--ta=')),1),sparse='--sparse'")
s=s.replace("sparse='--sparse' in sys.argv)","sparse='--sparse' in sys.argv,steps=next((tuple(map(int,s.split('=',1)[1].split(',')))for s in sys.argv if s.startswith('--A-steps=')),None))")
(P/'materialize_E35_one_defect_three_rectangles.py').write_text(s)
