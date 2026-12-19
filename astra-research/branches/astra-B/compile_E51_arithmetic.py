"""Maximal rank deletions using E37's free A row with previous zero preservation."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random
from itertools import product,combinations
from functools import cache
from pathlib import Path
import sys,json,time,gzip,hashlib
_HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(_HERE.parent/'astra-B'))
from math import gcd,lcm
from compile_E37_odd_shear import scrape
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE,N,System,Tape
HERE=_HERE
from optimize_E35_odd_adjoint import gauge
from e20_lane_adjoint import synth
from complete_fmm_crop import rows as actual_rows

def multishear(n,cutset,mask_override=None):
    """C-only drops at one defect; symbolic cohort from selected-column balance."""
    d=n//2;S=[2*d,n,n];cuts=tuple(d+x for x in cutset);x=d
    r=raw_module(n,False).lita_odd_rank(n)-2*d*(d+1)-4*d-1
    src=E/f'{n-1}x{n}x{n}_m{r}_Q_odd_LITA_successive_defect_fill.txt.gz';B=set()
    raw=drops(d,(0,),True) if mask_override is None else mask_override
    for j in cutset:
        B.update((('edge',(i,j),k)for i in range(d) if i!=j for k in (1,6)))
        B.update((('edge',(i,j),k)for i in cutset if i!=j for k in (4,11)))
        B.update((('column',(i,j),k)for i in range(d+1)if i!=j for k in (2,5)))
        B.update((('vert',(j,),k)for k in (1,2,4,5)))
        B.update((('boundary',(j,),k)for k in (23,27)))
    B-=raw; k=len(cutset); assert len(B)==k*(4*d+2)+2*k*(k-1),(n,cutset,len(B))
    M=raw_module(n,False);tags={(z,w,h)for f,T in trace(M,d)for z,w,h in T} - raw;assert len(tags)==r
    E0=dict(after=[S[0]-len(cuts),S[1],S[2]],after_merge_rank=len(tags)-len(B),source=src.name)
    return E0,(0,x,cuts),tags,{t:(2,)for t in B}

def predicted_cut(n):
    d=n//2;A={('tri',(0,2,3),1),('vert',(3,),1),('vert',(3,),3),('boundary',(3,),15)}
    C={('boundary',(3,),k) for k in (23,27)}|{('vert',(3,),k) for k in (1,2,4,5)}
    A.update(('edge',(3,j),k) for j in range(d) if j!=3 for k in (0,3))
    A.update(('column',(3,j),4) for j in range(d+1) if j!=3)
    C.update(('edge',(j,3),k) for j in range(d) if j!=3 for k in (1,6) if (j,k)!=(0,1))
    assert len(A-C)==3*d+1 and len(C)==2*d+3 and len(A&C)==1
    S=[2*d-1,2*d,2*d+1];before=raw_module(n,False).lita_odd_rank(n)-4*d*(d+1)-6*d-2
    return dict(after=S,after_merge_rank=before-len(A|C)),(0,d,d+3),{k:tuple(v for v,X in ((0,A),(2,C)) if k in X) for k in A|C}

def explicit_ghost(index,d):
    L=d-1;cube=lambda j:index[('cube',(0,3,j),0)];q0=index['cube',(0,1,2),0];q1=index['tri',(0,3,1),0];qL=cube(L);qD=cube(d)
    H=[{} for _ in range(2*d)];H[0]=H[2]={qL:F(1)};H[1]={qL:F(1),q1:F(1)};H[3]={qL:F(1),q0:F(-1)}
    for i in range(4,L):H[i]={qL:F(1),cube(i):F(-1)}
    H[L]={qD:F(1),qL:F(-1)}
    J=(q0,q1,*[cube(j) for j in range(4,d+1)]);assert len(J)==d-1
    return J,H

def predicted_multi(n,K,clean_gamma=False):
    d=n//2;assert set(K)<=set(range(3,d-1)) and 3 in K
    A=set() if clean_gamma else {('tri',(0 if h==3 else h,2,3),1) for h in K};C=set()
    for h in K:
        A|={('vert',(h,),1),('vert',(h,),3),('boundary',(h,),15)}
        A.update(('edge',(h,j),s) for j in range(d) if j!=h for s in (0,3))
        A.update(('column',(h,j),4) for j in range(d+1) if j!=h)
        C|={('boundary',(h,),s) for s in (23,27)}|{('vert',(h,),s) for s in (1,2,4,5)}
        C.update(('edge',(j,h),s) for j in range(d) if j!=h for s in (1,6) if (j,s)!=(0,1))
    C.update(('edge',(i,j),s) for i in K for j in K if i!=j for s in (4,11))
    k=len(K);S=[2*d-k,2*d,2*d+1];before=raw_module(n,False).lita_odd_rank(n)-4*d*(d+1)-6*d-2
    assert len(A|C)==k*(5*d+4-int(clean_gamma))+2*k*(k-1)
    return dict(after=S,after_merge_rank=before-len(A|C)),(0,d,tuple(d+h for h in K)),{q:tuple(p for p,V in ((0,A),(2,C)) if q in V) for q in A|C}

def tkey(t):
    k,V,b=t;V=tuple(V)
    if k=='cube':V=next(Q for j in range(3) if (Q:=V[j:]+V[:j])==tuple(sorted(Q)) or Q==tuple(sorted(Q,reverse=True)))
    return k,V,b

def multi_ghost(index,d,K,clean_gamma=False,piA=None):
    L=d-1;U=[i for i in range(d) if i not in K];qgamma=index['cube',(0,1,2),0];pivot=[] if clean_gamma else [qgamma];gamma={} if clean_gamma else {qgamma:F(-1)}
    def plus(*terms):
        R=defaultdict(F)
        for c,V in terms:
            for k,w in V.items():R[k]+=c*w
        return {k:w for k,w in R.items() if w}
    def cube(h,j):
        if piA and j<d and j not in K and (j!=0 or not piA.endswith('-omit0')):
            u,v=(j,h) if piA.startswith('incoming') and j else (h,j)
            i=index['edge',(u,v),4];pivot.append(i);return {i:F(-1)}
        i=index[tkey(('cube',(0,h,j) if j else (1,h,0),0))];pivot.append(i);return {i:F(1)}
    qD={h:cube(h,d) for h in K};q={};P={}
    for h in K:
        P[h,h]=plus((1,qD[h]),(1,gamma))
        for j in U:
            if not clean_gamma and h==3 and j in (0,2):P[h,j]=qD[3];continue
            q[h,j]=cube(h,j);P[h,j]=plus((1,qD[h]),(-1,q[h,j]))
    for h in K:
        for j in K:
            if j==h:continue
            if not clean_gamma and h==3:P[h,j]=plus((1,gamma),(1,q[j,2]),(1,qD[3]));continue
            q[h,j]=cube(h,j);P[h,j]=plus((1,qD[h]),(-1,q[h,j]),(1,gamma),*(([(1,q[j,0])] if (clean_gamma or j!=3) else [])))
    H=[]
    for h in K:H.extend([P[h,L] if j==L else plus((1,P[h,j]),(-1,P[h,L])) for j in range(d)]+[{} for j in range(d)])
    assert len(pivot)==len(set(pivot))==len(K)*(d-1+int(clean_gamma))
    return tuple(pivot),H

def integrate_cubic(T,O,W,tags,K,Y=None,compact_low=None,cube_pivots=False,following_K=()):
    rules=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text());I={tkey(t):i for i,t in enumerate(tags)};C=[];checks=0
    R1,R2=map(actual_rows,T[1:]);P=[]
    for J in combinations(K,3):
        def cv(t):k,V,b=t;return tkey((k,tuple(J[i] for i in V),b))
        for rule in rules:
            p=I[cv(('cube',rule['orientation'],1) if cube_pivots else rule['pivot'])];D={I[cv(t)]:F(v) for t,v in rule['terms']};z=defaultdict(F)
            for i,c in D.items():
                for (u,s),(v,w) in product(R1(O[1][i]).items(),R2(O[2][i]).items()):z[u,v]+=c*s*w
            assert not any(z.values()),('pair mismatch',J,tags[p],sum(bool(x) for x in z.values()))
            assert D[p];D={i:c/D[p] for i,c in D.items()};P.append(p);C.append(D);checks+=len(z)
    K0=set(P);assert len(K0)==len(P) and all(K0&set(C0)=={p} for p,C0 in zip(P,C))
    A=T[0];o=list(O[0]);orig=o[:];G=defaultdict(list);structured=0
    if Y is None:
        for p,D in zip(P,C):
            for i,c in D.items():
                if i not in K0:G[i].append(-c*W[p]/W[i]*N(A,orig[p]))
        for i,Z in G.items():o[i]=(N(A,o[i])+sum(Z,A.zero)).x
    else:
        from scout_E37_pair_patch_arc_gauge import arcs
        @cache
        def pair(u,v,V):return sum((a*Y[k,u,v] for k,a in V),A.zero)
        H=defaultdict(list);bound=0
        histogram=Counter()
        for p,D in zip(P,C):
            local_adds=0;shapes={}
            for i,c in D.items():
                if i==p:continue
                if tags[i][0]=='edge':H[tags[i][1]].append(p);continue
                assert W[p]==W[i]==1
                R=defaultdict(lambda:defaultdict(F))
                for t in (i,p):
                    for k,u,v,a in arcs(tags[t]):R[u,v][k]+=a*(1 if t==i else -c)
                if compact_low is not None:shapes[i]=R;continue
                L=[(u,v,tuple((k,w) for k,w in sorted(Q.items()) if w)) for (u,v),Q in sorted(R.items()) if any(Q.values())]
                o[i]=sum((pair(u,v,Q) for u,v,Q in L),A.zero).x;local_adds+=len(L)-1
            if compact_low is not None:
                from compact_cubic_A_palette import lower
                V=tags[p][1];omit=I[tkey(('cube',V,0))] if cube_pivots and all(j in following_K for j in V) else None
                rr,local_adds=lower(A,tuple(zip(V,V[1:]+V[:1])),shapes,compact_low,pair,omit=omit)
                for i,w in rr.items():o[i]=w
            else:assert local_adds==11 and not cube_pivots
            histogram[local_adds]+=1;bound+=local_adds
        assert bound<=(6 if compact_low is not None else 11)*len(P)
        if compact_low is not None:print('compact A cubic local gates',dict(histogram),flush=True)
        pos=tuple(sorted(K));ix={j:i for i,j in enumerate(pos)};stack={}
        outgoing={i:sum((Y[3,i,j] for j in pos if j!=i),A.zero) for i in pos} if cube_pivots else {}
        incoming={i:sum((Y[3,j,i] for j in pos if j!=i),A.zero) for i in pos} if cube_pivots else {}
        for k in (1,2,3):
            for i in pos:
                for orientation in (0,1):
                    L=[A.zero]
                    for j in pos:L.append(L[-1]+(A.zero if i==j else Y[k,i,j] if orientation==0 else Y[k,j,i]))
                    stack[k,i,orientation]=L
        rout=lambda k,i,j:stack[k,i,0][j]
        cin=lambda k,i,j:stack[k,i,1][j]
        n=len(pos)
        @cache
        def edge_sum(x,y):
            if cube_pivots:return -(n-2)*Y[3,x,y]-outgoing[y]-incoming[x]+2*Y[3,y,x]
            s=min(ix[x],ix[y]);T=n-s-2
            R=s*Y[2,x,y]+cin(1,x,s)-rout(3,y,s)
            if x<y:return R+T*Y[1,x,y]+rout(2,y,n)-rout(2,y,s+1)-(cin(3,x,n)-cin(3,x,s+1)-Y[3,y,x])
            return R-T*Y[3,x,y]+rout(1,y,n)-rout(1,y,s+1)-Y[1,y,x]+cin(2,x,n)-cin(2,x,s+1)
        for u,v in H:
            for k in (2,7):
                i=I['edge',(u,v),k];o[i]=(N(A,o[i])-edge_sum(u,v)).x
        structured=bound
        # All prefixes are factored forms, not heuristic numerical estimates.
        # Cross-check every altered factor at the selected fixture exactly.
        X0=actual_rows(A);c0=0
        for p,D in zip(P,C):
            for i,c in D.items():
                if i!=p:G[i].append(-c*W[p]/W[i]*N(A,orig[p]))
        for i,Z in G.items():
            Y0=(N(A,orig[i])+sum(Z,A.zero)).x
            assert X0(Y0)==X0(o[i]),tags[i];c0+=1
        print('structured cubic factor replay',c0,'inside A gates',structured,flush=True)
    O=[o,*O[1:]]
    return ([tuple(v for j,v in enumerate(R) if j not in K0) for R in O], [w for j,w in enumerate(W) if j not in K0],len(K0),checks,tuple(t for j,t in enumerate(tags) if j not in K0),structured)

def full_portfolio(d,S,edge_columns=False,reverse_gap=False,pi_gamma=False):
    """E51 proof portfolio: one exact pivot per physical deleted row variable."""
    L,D=d-1,d
    def cube(v,s=0):return 'cube',next(w for i in range(3)for w in [v[i:]+v[:i]]if w[0]<w[1]<w[2]or w[2]<w[1]<w[0]),s
    e=tuple(pi_gamma) if isinstance(pi_gamma,(tuple,list)) else (2,0)
    if pi_gamma:assert len(set(e))==2 and all(0<=j<d and j not in S for j in e)
    pivot=[('edge',e,4) if pi_gamma else cube((1,2,L))];secondary={('edge',e,11)} if pi_gamma else set()
    for h in S:
        for i in range(d):
            if i==h:continue
            u=(2,h,i)if i in (0,1)else(1,h,i)
            if edge_columns:
                pivot.append(('edge',(h,i),0));secondary.add(('column',(h,i),4))
            else:pivot.append(cube(u,1))
            if (i,h)==(2,3) and reverse_gap:continue
            if i in S or i==0 or (i,h)==(2,3):pivot.append(cube(u,0))
            else:
                pivot.append(('edge',(i,h),4));secondary.add(('edge',(i,h),11))
        if reverse_gap:
            pivot.append(('edge',(h,1),4));secondary.add(('edge',(h,1),11))
        elif h!=3:pivot.append(('tri',(h,0,1),0))
        pivot.extend((cube((1,h,D)),('column',(h,0),2)))
    assert len(set(pivot))==len(pivot)==len(S)*(2*d+1)
    assert len(secondary)==len(S)*(d-len(S)-1)-1+(len(S)*(d-1)if edge_columns else 0)+(len(S)if reverse_gap else 0)+int(bool(pi_gamma))
    return pivot,secondary

def two_exterior_portfolio(d,K):
    """Use only the two exterior anchors 0,L; supports arbitrarily many ordinary cuts."""
    L=d-1;assert 3 in K and set(K)<=set(range(1,L))
    cube=lambda V:tkey(('cube',V,0))
    p=[('edge',(L,0),4)];q={('edge',(L,0),11)}
    for h in K:
        p.extend((('edge',(h,0),4),cube((0,h,d)),('column',(h,0),2)));q.add(('edge',(h,0),11))
        for i in range(d):
            if i==h:continue
            p.append(('edge',(h,i),0));q.add(('column',(h,i),4))
            if (h,i)==(3,L):continue
            if i==0:p.append(('edge',(0,h),11))
            elif i in K:p.append(cube((0,h,i)))
            else:p.append(('edge',(i,h),4));q.add(('edge',(i,h),11))
    assert len(set(p))==len(p)==len(K)*(2*d+1)
    assert len(q)==len(K)*(2*d-len(K)-1)
    return p,q

def two_exterior_formula(T,O,index,K,d):
    L=d-1;t=d-2;raw=lambda tag:N(T,O[index[tkey(tag)]])
    cube=lambda V:raw(('cube',V,0));z=lambda h,j:raw(('edge',(h,j),0))
    pi=lambda i,j:raw(('edge',(i,j),11 if i==0 else 4))
    G=pi(L,0);Dr={h:pi(0,h)-pi(h,0)+z(h,0)for h in K};P={};Q={};Pd={};Xd={}
    for h in K:
        Xd[h]=cube((0,h,d));
        for i in range(d):
            if i not in K:P[h,i]=-Dr[h]-G if (h,i)==(3,L) else pi(i,h)-Dr[h]-G
        Pd[h]=raw(('column',(h,0),2))-P[h,0]
    for h in K:
        for i in K:P[h,i]=T.zero if i==h else -G-cube((0,h,i))-P[i,0]
        for i in range(d):Q[h,i]=T.zero if i==h else P[h,i]+Dr[h]-Dr.get(i,T.zero)+z(h,i)
    M=sum(Dr.values(),T.zero)/(2*t);O=[]
    for h in K:
        x=Pd[h]-G+M-Xd[h];pL=Pd[h]+P[h,L];u=[P[h,i]-P[h,L] for i in range(L)]+[pL-x]
        v=[Dr[h]+P[h,i]-Q[h,i] for i in range(L)];v.append(Dr[h]+P[h,L]-Q[h,L]+sum(v,T.zero))
        O.extend((*u,*v,x))
    assert len(O)==len(K)*(2*d+1)
    return O

def reverse_gap_formula(T,O,index,K,d,pi_gamma=False):
    """Closed chart for E51's full outgoing high balance and two π pivots at anchor1."""
    L=d-1;t=d-2;D=d
    raw=lambda tag:N(T,O[index[tkey(tag)]])
    cube=lambda V:raw(('cube',V,0))
    z=lambda h,i:raw(('edge',(h,i),0))
    IN=lambda i,h:raw(('edge',(i,h),4))
    G=IN(*(tuple(pi_gamma) if isinstance(pi_gamma,(tuple,list)) else (2,0))) if pi_gamma else -cube((1,2,L));Dd={h:IN(1,h)-IN(h,1)+z(h,1) for h in K};P0={};Pd={};Q0={};Xd={}
    for h in K:
        Xd[h]=cube((1,h,D));P0[h,0]=-G-cube((2,h,0));Pd[h]=raw(('column',(h,0),2))-P0[h,0]
        for i in range(1,d):
            if i not in K:P0[h,i]=-G-Dd[h] if (h,i)==(3,2) else IN(i,h)-Dd[h]-G
    for h in K:
        for i in K:
            P0[h,i]=T.zero if i==h else -G-cube((1,h,i))-P0[i,1]
        for i in range(d):Q0[h,i]=T.zero if i==h else P0[h,i]+Dd[h]-Dd.get(i,T.zero)+z(h,i)
    Z0=sum(Dd.values(),T.zero)/(2*t);W=[]
    for h in K:
        x=Pd[h]-G+Z0-Xd[h];pL=Pd[h]+P0[h,L]
        U=[P0[h,i]-P0[h,L] for i in range(L)]+[pL-x]
        V=[Dd[h]+P0[h,i]-Q0[h,i] for i in range(L)]
        V.append(Dd[h]+P0[h,L]-Q0[h,L]+sum(V,T.zero))
        W.extend((*U,*V,x))
    assert len(W)==len(K)*(2*d+1)
    return W

def run(n,cutset=None):
    formula='--reverse-gap-formula' in sys.argv;colagg='--column-aggregate' in sys.argv;high_after='--high-after-fill' in sys.argv;two_exterior='--two-exterior' in sys.argv;reverse_gap=two_exterior or '--reverse-gap-portfolio' in sys.argv;pi_gamma=next((tuple(map(int,x.split('=',1)[1].split(','))) for x in sys.argv if x.startswith('--pi-gamma-edge=')),'--pi-gamma' in sys.argv);assert not pi_gamma or reverse_gap;sevenB='--B-seven-steiner' in sys.argv;assert not (formula or high_after) or reverse_gap;edge_columns=reverse_gap or '--edge-column-portfolio' in sys.argv;portfolio=edge_columns or '--portfolio' in sys.argv;start=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False)
    uniform='--uniform' in sys.argv;cubic='--cubic' in sys.argv;clean_gamma='--off-anchor-gamma' in sys.argv;fast_cubic='--fast-cubic' in sys.argv;fast_fill='--fast-fill' in sys.argv;assert not fast_fill or clean_gamma;assert not fast_cubic or cubic;assert not cubic or bool(cutset)
    gamma_suffix='-two-exterior' if two_exterior else ('-pi-gamma-'+'-'.join(map(str,pi_gamma))) if isinstance(pi_gamma,tuple) else '-pi-gamma' if pi_gamma else ''
    balC='--balanced-C' in sys.argv;partialA='--partial-A' in sys.argv;compactA='--compact-A-cubic' in sys.argv;cube_pivots='--cube-pivots' in sys.argv
    assert not cube_pivots or (compactA and cubic);assert not sevenB or cube_pivots
    assert not compactA or (fast_cubic and (uniform or reverse_gap) and cutset)
    assert not partialA or (uniform and cutset)
    piA=next((x.split('=',1)[1] for x in sys.argv if x.startswith('--pi-A=')),None)
    assert piA is None or (clean_gamma and piA in ('incoming','outgoing','incoming-omit0','outgoing-omit0'))
    assert not clean_gamma or (uniform and cutset);anchor=(1,2) if clean_gamma else None
    old=drops(d,(0,),True)
    if two_exterior:
        anchor=(d-1,3)
        for k in (4,11):old.remove(('edge',(2,3),k));old.add(('edge',anchor,k))
    elif clean_gamma:
        for k in (4,11):old.remove(('edge',(2,3),k));assert ('edge',(1,2),k) not in old;old.add(('edge',(1,2),k))
    tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old];index={t:i for i,t in enumerate(tags)}
    if uniform:meta,projection,bad=predicted_cut(n) if cutset is None else predicted_multi(n,cutset,clean_gamma)
    else:
        meta,projection,tag_set,bad=scrape(n,(0,1)) if cutset is None else multishear(n,cutset,old if two_exterior else None);assert len(tags)==len(tag_set) and set(tags)==tag_set
    ymeta=tuple(range(d+1)) if fast_fill else None
    BalA=dict(high_balance_rows=set(cutset),balance_exclude=set(cutset) if cubic else None) if partialA else {}
    V0=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,gamma_anchor=anchor,metadata_K=ymeta,**BalA);A0,u0=V0[:2]
    V1=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,row_ghost=True,gamma_anchor=anchor,metadata_K=tuple(range(d+1)) if colagg else tuple(range(d)) if high_after else cutset if fast_cubic else None,**BalA);A1,u1=V1[:2]
    a,b,c=meta['after'];assert A0.n==a*b;residual=A1.n-A0.n;assert residual==b*(len(cutset) if cutset else 1)
    balance_A_checks=0
    if partialA:
        for ghost,T,U0 in ((False,A0,u0),(True,A1,u1)):
            T0,V=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,row_ghost=ghost,gamma_anchor=anchor);X,Y=actual_rows(T0),actual_rows(T)
            valid=lambda U:{j:w for j,w in U.items() if not ghost or j<A0.n or (j-A0.n)%b<d}
            for i,(k,F0,s) in enumerate(tags):
                if k not in ('cube','tri') or d in F0 or not any(j in cutset for j in F0) or (cubic and all(j in cutset for j in F0)):continue
                assert valid(X(V[i]))==valid(Y(U0[i])),('A high balance',ghost,tags[i]);balance_A_checks+=1
    @cache
    def dh(i):
        if i<0:return {p:-v for p,v in dh(-i).items()}
        if i<=A0.n:return {}
        if i<=A1.n:return {i-A0.n-1:F(1)}
        k,x,y=A1.code[i]
        if k=='S':return {j:v*y for j,v in dh(x).items()}
        r=dict(dh(x))
        for p,v in dh(y).items():
            w=r.get(p,F(0))+v
            if w:r[p]=w
            else:r.pop(p,None)
        return r
    rows=[dh(x) for x in u1];protected=[index[t] for t,v in bad.items() if 0 in v and 2 not in v]
    C=System()
    for i in protected:C.add(rows[i],{},i)
    rr=len(C.R);actual=actual_rows(A0);options=[i for i,q in enumerate(tags) if q not in bad and rows[i]];choices=[];sel=[];best=None
    rng=Random(519700+n)
    menus=[sorted(options,key=lambda i:(len(rows[i]),tags[i][0] not in ('vert','boundary'),i)),sorted(options,key=lambda i:(tags[i][0]!='vert',len(rows[i]),i)),options]
    for attach in sorted(E.glob(f'{a}x{b}x{c}_m*_Q_odd_LITA_E37-shear-pairs-recipe.json'),reverse=True):
        C0=json.loads(attach.read_text());tt=[index[(k,tuple(v),h)] for k,v,h in C0['pivots']]
        menus.insert(0,[*tt,*[i for i in options if i not in set(tt)]])
    for u in range(1):
        if u<len(menus):cand=menus[u]
        else:
            cand=list(options);rng.shuffle(cand);cand.sort(key=lambda i:len(rows[i]))
        if uniform:keep,H=explicit_ghost(index,d) if cutset is None else multi_ghost(index,d,cutset,clean_gamma,piA)
        else:
            Z=C.copy();keep=[]
            if portfolio:
                cand0,_=two_exterior_portfolio(d,cutset) if two_exterior else full_portfolio(d,cutset,edge_columns,reverse_gap,pi_gamma);assert not(set(cand0)&(old|set(bad)));cand=[index[t]for t in cand0]
            for i in cand:
                ans,_=Z.add(rows[i],{i:F(-1)},i)
                if ans>0:keep.append(i)
                if len(Z.R)==residual:break
            H=Z.solution(residual)
            if portfolio:assert len(keep)==len(cand)
        nvars=sum(bool(q) for q in H);nz=sum(len(q) for q in H)
        added=tuple(keep);allzero=set(protected)|set(added)
        # Verify every initial and additional cancellation exactly in free coordinates.
        for i in allzero:
            W=defaultdict(F)
            for k,v0 in rows[i].items():
                for j,v1 in H[k].items():W[j]+=v0*v1
            assert {j:w for j,w in W.items() if w}==({i:F(-1)} if i in added else {}),(tags[i],W)
        F0=[]
        for j,V in enumerate(H):
            v=defaultdict(F);v[projection[1]*b+j%b]=F(1)
            for i,z in V.items():
                for h,w in actual(u0[i]).items():v[h]+=z*w
            F0.append({h:w for h,w in v.items() if w})
        score=sum(sum(abs(x)!=1 for x in v.values())+max(0,len(v)-1) for v in F0)
        choices.append(dict(path=u,independent=len(keep),fill_nonzero_rows=nvars,fill_nonzero_coefficients=nz,physical_set_cost=score,pivot_tags=[tags[i] for i in keep]))
        sel.append((tuple(keep),H,F0))
        if best is None or (-len(keep),score,nz)<best[0]:best=((-len(keep),score,nz),u)
        print({**choices[-1],'pivot_tags':choices[-1]['pivot_tags'][:25]},flush=True)
    _,choice=best;keep,H,F0=sel[choice];keep=set(keep)
    protected_dependent={('edge',(0,h),7) for h in (cutset or ()) if clean_gamma or h!=3} if uniform else set()
    if portfolio:_,protected_dependent=two_exterior_portfolio(d,cutset) if two_exterior else full_portfolio(d,cutset,edge_columns,reverse_gap,pi_gamma)
    if piA:
        protected_dependent={('edge',((i,h) if piA.startswith('incoming') and i else (h,i)),11)
                             for h in cutset for i in range(d) if i not in cutset and (i or not piA.endswith('-omit0'))}
    assert not (set(bad)|old|{tags[i] for i in keep}) & protected_dependent
    support=tuple(i for i,t in enumerate(tags) if t not in bad and i not in keep and t not in protected_dependent);dead=set(old)|set(bad)|{tags[i] for i in keep}|protected_dependent
    aux=[sum((v*N(A0,u0[i]) for i,v in sorted(x.items())),A0.zero) for x in H]
    phy=[sum((v*A0.atom(i) for i,v in sorted(x.items())),A0.zero) for x in F0]
    aux2=[];fast_fill_checks=0
    if formula:
        aux2=two_exterior_formula(A0,u0,index,cutset,d) if two_exterior else reverse_gap_formula(A0,u0,index,cutset,d,pi_gamma)
        for i,(V1a,V2a) in enumerate(zip(aux,aux2,strict=True)):
            X=actual(V1a.x);Y=actual(V2a.x);assert X==Y,('reverse-gap exact chart',i,list(X.items())[:5],list(Y.items())[:5]);fast_fill_checks+=len(X)
    elif fast_fill and piA:
        from compile_E39_AB_double import pi_A_formula
        V0a=pi_A_formula(A0,u0,index,cutset,d,piA);aux2=[v for h in cutset for v in [*V0a[h],*([A0.zero]*d)]]
        for i,(V1a,V2a) in enumerate(zip(aux,aux2,strict=True)):
            X=actual(V1a.x);assert X==actual(V2a.x),(cutset,i);fast_fill_checks+=len(X)
    elif fast_fill:
        Y={(i,j):N(A0,v) for (k,i,j),v in V0[2].items() if k==0};L=d-1
        R={h:Y[h,L]+Y[L,0] for h in cutset};C={i:Y[1,i]+Y[0,1] for i in cutset}
        S0={h:C[h]+Y[h,0] for h in cutset}
        for h in cutset:
            for i in range(d):
                if i==0:Z=Y[0,h]+R[h]-S0[h]
                elif i==h:Z=Y[0,h]+R[h]
                elif i==L:Z=Y[h,d]+Y[d,0]-R[h]
                elif i in C:Z=R[h]-Y[h,i]+C[i]
                else:Z=R[h]-Y[h,i]-Y[i,0]
                aux2.append(Z)
            aux2.extend([A0.zero]*d)
        assert len(aux)==len(aux2)
        for I0,(V,W0) in enumerate(zip(aux,aux2,strict=True)):
            X=actual(V.x);Z0=actual(W0.x);err=[(j,str(X.get(j,0)),str(Z0.get(j,0))) for j in sorted(set(X)|set(Z0)) if X.get(j,0)!=Z0.get(j,0)]
            assert not err,(I0,cutset[I0//(2*d)],I0%(2*d),err[:8],H[I0]);fast_fill_checks+=len(X)
    sub={}
    # The physical added row enters the DAG as the copy of the kept row plus
    # its allocated ghost scalar. Replace that whole gate by the sparse form.
    for j in range(residual):
        x=projection[1]*b+j%b+1;y=A0.n+j+1
        ii=A1.defs.get(('A',*sorted((x,y))))
        if ii is not None:sub[ii]=phy[j]
    assert len(sub)==residual
    @cache
    def transfer(i,g):
        if i<0:return -transfer(-i,g)
        if not i:return A0.zero
        if i<=A0.n:return A0.atom(i-1)
        if i<=A1.n:return (aux2 if g==2 else aux)[i-A0.n-1]
        if g==1 and i in sub:return sub[i]
        k,x,y=A1.code[i]
        return transfer(x,g)+transfer(y,g) if k=='A' else transfer(x,g)*y
    modes=[]
    for g,all_rows in product(range(3 if fast_fill or formula else 2),(False,True)):
        oo0=tuple(transfer(u1[i],g).x if (all_rows or rows[i]) else u0[i] for i in support)
        modes.append((sum(live(A0,oo0)[1].values()),g,all_rows,oo0))
    min_live,g,all_rows,oo0=min(modes);high_audit=0;high_used=False
    if high_after:
        R0=actual_rows(A0)
        for h in cutset:
            for i in range(d):
                if i==h:continue
                X=transfer(V1[2][2,h,i],g)+transfer(V1[2][3,h,i],g);assert not R0(X.x),('high A after fill',h,i);high_audit+=1
        F1,uA=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,row_ghost=True,gamma_anchor=anchor,high_balance_rows=set(cutset),balance_exclude=set(cutset) if cubic else None)
        g0=2 if formula else 0
        @cache
        def aft(i):
            if i<0:return -aft(-i)
            if not i:return A0.zero
            if i<=A0.n:return A0.atom(i-1)
            if i<=F1.n:return (aux2 if g0==2 else aux)[i-A0.n-1]
            k,x,y=F1.code[i];return aft(x)+aft(y) if k=='A' else aft(x)*y
        OO=tuple(aft(uA[i]).x for i in support)
        for j,(u,v) in enumerate(zip(oo0,OO,strict=True)):
            if tags[support[j]][0] in ('tri','cube'):
                assert R0(u)==R0(v),('post-fill A palette',tags[support[j]]);balance_A_checks+=1
        alt=sum(live(A0,OO)[1].values())
        if alt<min_live:oo0=OO;high_used=True
        print('post-fill A palette exact',balance_A_checks,'high equalities',high_audit,'old/new',min_live,alt,flush=True)
    oo=[oo0];TT=[A0]
    for tag in protected_dependent:assert not actual_rows(A0)(transfer(u1[index[tag]],g).x),tag
    balance_checks=0;seven_B_checks=0
    for p in (1,2):
        A,V=build_map(n,p,S,Fill,P,Q,True,True,dead,tuned=True,external=True,project=projection,balanced_cols=set(cutset or [3]) if balC and p==2 else None,balance_cube_pivots=cube_pivots,seven_on=set(cutset or [3]) if sevenB and p==1 else None,balance_drops=(set(cutset or [3]) if cubic else set(),set()) if balC and p==2 else None);assert len(V)==len(support);TT.append(A);oo.append(V)
        if (balC and p==2) or (sevenB and p==1):
            A0u,V0u=build_map(n,p,S,Fill,P,Q,True,True,dead,tuned=True,external=True,project=projection);X,Y=actual_rows(A0u),actual_rows(A)
            for j,(u,v) in enumerate(zip(V0u,V,strict=True)):
                if p==1 and (tags[support[j]][0] not in ('tri','cube') or any(q not in cutset for q in tags[support[j]][1])):continue
                assert X(u)==Y(v),('phase palette proof',p,tags[support[j]])
                if p==1:seven_B_checks+=1
                else:balance_checks+=1
    W=[F(-t if tags[i][0] in ('tri','cube') and d in tags[i][1] else 1) for i in support];best0=None;extra=brent=0
    archtags=tuple(tags[i] for i in support)
    compiled_cube=0
    if cubic:oo,W,extra,brent,archtags,compiled_cube=integrate_cubic(TT,oo,W,archtags,cutset,{q:transfer(v,g) for q,v in V1[2].items()} if fast_cubic else None,set() if compactA else None,cube_pivots)
    colinfo={};preagg=None
    if colagg:
        preagg=(tuple(tuple(V) for V in oo),tuple(W),tuple(archtags))
        from install_E51_column_aggregate import aggregate_tape
        pal={q:transfer(v,g) for q,v in V1[2].items()}
        oo,W,archtags,colinfo=aggregate_tape(TT,oo,W,archtags,cutset,d,pal);print('uniform weighted-column aggregate',colinfo,flush=True)
    more=[]
    if '--prune' in sys.argv or '--archive' in sys.argv:
        expanded=list(map(actual_rows,TT));ok=[]
        for i,Q0 in enumerate(zip(*oo,strict=True)):
            zero_modes=tuple(p for p,q in enumerate(Q0) if not expanded[p](q));
            if zero_modes:more.append((archtags[i],zero_modes))
            else:ok.append(i)
        oo=[tuple(V[i] for i in ok) for V in oo];W=[W[i] for i in ok];archtags=tuple(archtags[i] for i in ok)
        print('extra algebraic zero factors',len(more),more[:5],flush=True)
    def gauge_candidates(K):
        U,V=zip(*(gauge(X,y,k) for X,y,k in zip(TT,oo,K,strict=True)))
        weights=[a*b*c*d for a,b,c,d in zip(W,*V,strict=True)];yield 'aggregate-first',U,weights
        if preagg is None or '--gauge-first-aggregate' not in sys.argv:return
        O0,W0,tag0=preagg;idx={tkey(t):i for i,t in enumerate(tag0)}
        R,S0=zip(*(gauge(X,y,k)for X,y,k in zip(TT,O0,K,strict=True)));AA=[];BB=[];CC=[];weights=[];expand_A=actual_rows(TT[0])
        for ii,(k,v,s0) in enumerate(archtags):
            i=idx[tkey((k,v,s0))];a0=N(TT[0],R[0][i]);sa=S0[0][i]
            if k=='column' and s0==5 and v[0] in cutset and v[1] not in cutset:
                h=idx['column',(v[0],d),5];a0=a0-(S0[0][h]/sa)*N(TT[0],R[0][h]);assert expand_A((sa*a0).x)==expand_A(oo[0][ii])
            AA.append(a0.x);BB.append(R[1][i]);CC.append(R[2][i]);weights.append(W0[i]*sa*S0[1][i]*S0[2][i])
        yield 'gauge-first',(AA,BB,CC),weights
    for K in ((False,False,False),(True,True,False),(True,True,True)):
        for order,U,X in gauge_candidates(K):
            D0,D1=[sum(live(T,O)[1].values()) for T,O in zip(TT[:2],U[:2])]
            B,Z=synth(TT[2],U[2],X,'target');out=dict(live(B,Z)[1]);ell=D0+D1+sum(out.values());item=dict(linear=ell,scales=K,gauge_order=order,output_ops=out,direct=(D0,D1,ell+TT[2].n-len(W)-D0-D1))
            if best0 is None or ell<best0[0]:best0=(ell,U,B,Z,item)
    ell,U,B,Z,item=best0;R=Random(519700+n);checks=0
    for trial in range(3):
        u=[F(R.randint(-3,4),R.randint(1,4)) for i in range(a*b)];v=[F(R.randint(-2,3),R.randint(1,3)) for i in range(b*c)]
        z=[x*y for x,y in zip(TT[0].evaluate(u,U[0]),TT[1].evaluate(v,U[1]),strict=True)];Y=B.evaluate(z,Z)
        assert Y==[sum(u[i*b+j]*v[j*c+l] for j in range(b)) for l in range(c) for i in range(a)];checks+=len(Y)
    orientation_results=[]
    if '--orient-linear' in sys.argv:
        shape=(a,b,c);r=len(W)
        for p in (0,1,2):
            q,s=(p+1)%3,(p+2)%3;best_linear=None
            for G in ((False,False,False),(True,True,False),(True,False,True),(False,True,True),(True,True,True)):
                for order,R0,WW in gauge_candidates(G):
                    O0,V0=synth(TT[p],R0[p],WW,'target');ex=sum(live(O0,V0)[1].values())
                    d0=[sum(live(TT[i],R0[i])[1].values())for i in (q,s)]
                    L0=ex+sum(d0);z=dict(output_phase=p,native_shape=[shape[q],shape[s],shape[p]],linear=L0,normalized_linear=L0+TT[p].n,scales=G,gauge_order=order,direct=[*d0,L0+TT[p].n-r-sum(d0)])
                    if best_linear is None or L0<best_linear[0]:best_linear=(L0,z,R0,O0,V0)
            _,z,R0,O0,V0=best_linear
            x=[F(R.randint(-2,3),R.randint(1,3))for _ in range(TT[q].n)];y=[F(R.randint(-2,3),R.randint(1,3))for _ in range(TT[s].n)]
            U0=TT[q].evaluate(x,R0[q]);V1=TT[s].evaluate(y,R0[s]);out0=O0.evaluate([u*v for u,v in zip(U0,V1,strict=True)],V0)
            expected=[sum(x[j*shape[s]+k]*y[k*shape[p]+i]for k in range(shape[s])) for i in range(shape[p])for j in range(shape[q])];assert out0==expected
            z['exact_outputs']=len(out0);orientation_results.append(z)
        print('matched orientation operation costs',orientation_results,flush=True)
    res=dict(N=n,uniform_explicit=uniform,portfolio=portfolio,edge_columns=edge_columns,reverse_gap=reverse_gap,two_exterior=two_exterior,pi_gamma=pi_gamma,fast_reverse_gap_formula=formula,high_after_fill=high_after,exact_high_equations=high_audit,high_after_fill_used=high_used,seven_B=sevenB,exact_seven_B_factor_checks=seven_B_checks,clean_gamma=clean_gamma,pi_A=piA,balanced_C=balC,exact_C_factor_checks=balance_checks,partial_balanced_A=partialA,compact_A_cubic=compactA,cube_pivots=cube_pivots,exact_A_factor_checks=balance_A_checks,known_dependent_count=len(protected_dependent),known_dependent_tags=sorted(protected_dependent),shape=meta['after'],rank=len(W),new_rank_deletions=len(keep),independent_cubic_deletions=extra,extra_dependent_vanishing=len(more),extra_vanishing_tags=more,exact_cubic_pair_checks=brent,compiled_cubic_A_internal_adds=compiled_cube,fast_cubic=fast_cubic,original_shear_rank=meta['after_merge_rank'],linear=ell,
             protected_tags=len(protected),protected_rank=rr,free_row_variables=residual,cutset=cutset,all_active_possible=len(options),selected=choices[choice],compilation=item,
             exact_output_checks=checks,column_aggregate=colinfo,orientation_results=orientation_results,row_evaluation=[dict(direct=c,fill_mode=p,all_rows=a) for c,p,a,_ in modes],selected_fill_mode=g,fast_fill_factor_coefficient_checks=fast_fill_checks,selected_all_rows=all_rows,choices=choices,fill=[[(tags[i],str(v)) for i,v in sorted(r.items())] for r in H],seconds=time.monotonic()-start)
    if '--archive' in sys.argv:
        name=f'{a}x{b}x{c}_m{len(W)}_Q_E51_single_defect_A_row_fill'+('-portfolio-reverse-gap' if reverse_gap else '-portfolio-edge-columns' if edge_columns else '-portfolio' if portfolio else '')+('-uniform' if uniform else '')+('-piA-'+piA if piA else '')+('-cube-pivots' if cube_pivots else '')+('-B-structured' if formula else '')+('-B-seven' if sevenB else '')+gamma_suffix+('-column-aggregate' if colagg else '')+'.txt.gz';h=hashlib.sha256();F0=[actual_rows(c0) for c0 in TT]
        with gzip.GzipFile(filename=str(HERE/name),mode='wb',mtime=0,compresslevel=5) as f:
            def put(q):f.write(q);h.update(q)
            put(f'FMMQ1 {a} {b} {c} {len(W)}\n'.encode())
            for w,Q0 in zip(W,zip(*oo,strict=True),strict=True):
                full=[]
                for i,R in zip(Q0,F0,strict=True):
                    J=R(i);assert J
                    d0=lcm(*(x.denominator for x in J.values()));F1=[(j,int(d0*x)) for j,x in sorted(J.items())];g0=gcd(*(x for j,x in F1))
                    w*=F(g0,d0);full.extend((len(F1),*(h for j,x in F1 for h in (j,x//g0))))
                put((' '.join(map(str,(w.numerator,w.denominator,*full)))+'\n').encode())
        res.update(archive=name,sha256_uncompressed=h.hexdigest());assert len(archtags)==len(W)
        (HERE/(name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(archtags)+'\n')
    (HERE/(f'E51-ODD-SINGLE-DEFECT-ROW-COMPLETION-n{n}'+('-portfolio-reverse-gap' if reverse_gap else '-portfolio-edge-columns' if edge_columns else '-portfolio' if portfolio else '')+('-uniform' if uniform else '')+('' if not cutset else '-multi-' + ','.join(map(str,cutset)))+('-cubic' if cubic else '')+('-clean-gamma' if clean_gamma else '')+('-fast' if fast_cubic else '')+('-fast-fill' if fast_fill else '')+('-pruned' if more else '')+('-piA-'+piA if piA else '')+('-balanced-C' if balC else '')+('-partial-A' if partialA else '')+('-compact-A-cubic' if compactA else '')+('-cube-pivots' if cube_pivots else '')+('-B-structured' if formula else '')+('-high-after-fill' if high_after else '')+('-B-seven' if sevenB else '')+gamma_suffix+('-column-aggregate' if colagg else '')+('-orient-linear' if '--orient-linear' in sys.argv else '')+('-gauge-first' if '--gauge-first-aggregate' in sys.argv else '')+'.json')).write_text(json.dumps(res,indent=2)+'\n');print({k:v for k,v in res.items() if k not in ('choices','fill')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,next((w for w in sys.argv[2:] if not w.startswith('-')),'').split(','))) if any(not w.startswith('-') for w in sys.argv[2:]) else None)
