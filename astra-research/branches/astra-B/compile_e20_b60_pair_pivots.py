"""Arithmetic compiler for E's extra exact two-factor dependencies after B60."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import gc,json,sys,heapq,math,random
HERE=Path(__file__).resolve().parent
ASTRA_E=HERE.parent/'astra-E'
sys.path.insert(0,str(ASTRA_E))

from sympy import Matrix, sympify, Symbol
from scout_B1_pair_orbit_kernels import data, keys as map_keys
from finite_e20_d13_orbit_kernel import marked,axes
from e12_circuit import N,Tape,Source,TREE,weighted_adjoint
from complete_fmm_crop import rows
from fast_exact_trace_merge import merge
from e20_lane_adjoint import synth
from specialize_fmm_crop import cropped


def pure_state(T,p):
    k,V,b=T;i,j,l=V;a,c=(2,1) if b==0 else (1,2)
    if k=='triangle_cube':J=[(b,i,j,1),(b,j,l,1),(b,l,i,1)]
    elif p==0:J=[(a,j,l,1),(c,l,i,1),(b,i,j,-1)]
    elif p==1:J=[(a,i,j,1),(c,j,l,1),(b,l,i,-1)]
    else:J=[(a,l,i,1),(c,i,j,1),(b,j,l,-1)]
    start=V.index(min(V));Q=V[start:]+V[:start];A=tuple(zip(Q,Q[1:]+Q[:1]))
    w={(u,v):e*(col+1) for col,u,v,e in J};state=tuple(w[i] for i in A)
    sg=1 if state[0]>0 else -1
    return Q,tuple(sg*w for w in state),sg

def projected_mapper(d,T,source):
    if T is source:return lambda i:N(T,i)
    D=json.loads((HERE/'CROP-COMPLETION-E20-d19-COORDINATES.json').read_text())
    if d!=19:D=map_keys(D,d)
    a,b,c=D['source_shape'];assert source.n==a*c and T.n==(a-1)*c
    A=[T.zero];ix=D['deleted_coordinate']
    fill=[sum((F(q)*T.atom(k) for k,q in r),T.zero) for r in D['completion_rows']]
    for h,k in product(range(c),range(a)):
        A.append(fill[h] if k==ix else T.atom(h*(a-1)+k-int(k>ix)))
    def val(i):return A[i] if i>=0 else -A[-i]
    for g,i,j in source.code[source.n+1:]:A.append(val(i)+val(j) if g=='A' else val(i)*j)
    return val

def lift_cube_updates(d,T,O,orig,p,tag,jobs,P,R):
    """Reuse the 15-gate ordinary cube tree after adding arbitrary pivot offsets."""
    src=R[p];t_old=src.y(0,0,1).C;trans=projected_mapper(d,T,t_old);seen=defaultdict(list);handled=set()
    for i in jobs:
        x=tag[i];k,V,b=x
        if k not in ('triangle','triangle_cube') or not all(src.ord(a) for a in V):continue
        Q,h,s=pure_state(x,p);seen[Q].append((i,h,s,tuple(s*w for w in jobs[i])))
    novel=set();z=(0,0,0);basecode=len(T.code);mismatch=0
    for Q,terms in seen.items():
        state={z:T.zero};A=tuple(zip(Q,Q[1:]+Q[:1]));old=src.tree_eval(Q)
        target={h:w for _,h,_,w in terms};assert len(target)==len(terms)==8
        clean=all((s*trans(old[h].x)).x==orig[i] for i,h,s,w in terms)
        if not clean:
            mismatch+=1;continue
        Z=(F(0),)*len(P)
        for a,b,h,s in TREE:
            raw=trans(src.arc_delta(*A[h],s*a[h],b[h]).x)
            jump=tuple(x-s*y for x,y in zip(target.get(b,Z),target.get(a,Z),strict=True))
            if any(jump):
                novel.add((raw.x,jump))
                raw+=sum((q*z for q,z in zip(jump,P) if q),T.zero)
            state[b]=s*state[a]+raw
        for i,h,s,_ in terms:
            O[i]=(s*state[h]).x;handled.add(i)
    return handled,dict(cubes=len(seen)-mismatch,mismatching_cubes=mismatch,arc_shifts=len(novel),
                        pure_terms=len(handled),new_tape_nodes=len(T.code)-basecode)

def fold_offsets(T,O,keep,jobs,P,depth=3):
    """Fold a pivot shift into an ancestor used by many different linear forms."""
    changes={k:tuple(w) for k,w in jobs.items() if any(w)}
    cand=defaultdict(dict);by=defaultdict(list);roots=[O[k] for k in keep]+[x.x for x in P]
    live,_=T.live(roots);fan=Counter(map(abs,roots))
    for k in live:
        if k<=T.n:continue
        op,a,b=T.code[k];fan[abs(a)]+=1
        if op=='A':fan[abs(b)]+=1
    def push(k,x,w,path):
        if not x:return
        key=(abs(x),w if x>0 else tuple(-q for q in w))
        if k not in cand[key]:
            cand[key][k]=(x>0,path);by[k].append(key)
        if abs(x)<=T.n or len(path)>=depth or fan[abs(x)]!=1:return
        op,a,b=T.code[abs(x)];sign=1 if x>0 else -1
        if op=='A':
            push(k,sign*a,w,(*path,('A',sign*b)))
            push(k,sign*b,w,(*path,('A',sign*a)))
        else:
            assert b
            push(k,sign*a,tuple(q/b for q in w),(*path,('S',b)))
    for k,w in changes.items():push(k,O[k],w,())
    conn=[(-len(a),key) for key,a in cand.items()];heapq.heapify(conn)
    used=set();groups=Counter();levels=Counter();start=len(T.code)
    while conn:
        nv,key=heapq.heappop(conn);L=cand[key];todo=[x for x in L if x not in used]
        if len(todo)!=-nv:
            if todo:heapq.heappush(conn,(-len(todo),key))
            continue
        i,w=key;root=N(T,i)+sum((q*x for q,x in zip(w,P) if q),T.zero);groups[len(todo)]+=1
        for k in todo:
            sg,path=L[k];x=root if sg else -root
            for op,a in reversed(path):x=x+N(T,a) if op=='A' else x*a
            O[k]=x.x;levels[len(path)]+=1
        used.update(todo)
    assert len(used)==len(changes)
    return dict(patched=len(changes),shared_roots=sum(groups.values()),groups=dict(groups),levels=dict(levels),
                paths_considered=sum(map(len,by.values())),new_tape_nodes=len(T.code)-start)

def beta_perturb(d,T,O,orig,p,tag,jobs,P,R,restore):
    """Inject pivot shifts once into beta columns and replay exact residuals."""
    src=R[p];t_old=src.y(0,0,1).C;wrapped=src.Y.__wrapped__
    env=dict(zip(wrapped.__code__.co_freevars,(c.cell_contents for c in wrapped.__closure__),strict=True))
    bg=env['beta_new'] if src.bulk else env['bg']
    beta_q=None
    for i,w in jobs.items():
        h,V,b=tag[i]
        if h=='triangle_cube' and all(src.ord(x) for x in V):
            beta_q=tuple(c/3 for c in w);break
    if not beta_q or not any(beta_q):return jobs,None
    fixes=[]
    for op in ('row','col'):
        if (op=='row' and 'r' not in restore) or (op=='col' and 'c' not in restore):continue
        for k in (0,1,2,3):
            for i in range(d+1):fixes.append(getattr(src,op)(k,i).x)
    trans=projected_mapper(d,T,t_old);zero=(F(0),)*len(P)
    inj={}
    for j in range(5,d-1):
        a=trans(bg[j].x).x;assert a
        w=beta_q if a>0 else tuple(-q for q in beta_q)
        assert abs(a) not in inj or inj[abs(a)]==w
        inj[abs(a)]=w
    kept_zero={abs(trans(x).x) for x in fixes}
    assert not (kept_zero&set(inj)),(p,restore,kept_zero&set(inj))
    origcode=T.code.copy();out=[N(T,k) for k in range(T.n+1)];delta=[zero]*(T.n+1)
    def val(i):return out[i] if i>=0 else -out[-i]
    def amp(i):return delta[i] if i>=0 else tuple(-x for x in delta[-i])
    for u,(op,a,b) in enumerate(origcode[T.n+1:],T.n+1):
        wa=amp(a);w=tuple(x+y for x,y in zip(wa,amp(b))) if op=='A' else tuple(x*b for x in wa)
        if u in kept_zero:
            if 'z' in restore and any(w):
                x=val(a)+val(b) if op=='A' else val(a)*b
                out.append(x-sum((q*P0 for q,P0 in zip(w,P) if q),T.zero))
            else:out.append(N(T,u))
            delta.append(zero);continue
        if u in inj:
            q=inj[u];q0=tuple(x+y for x,y in zip(w,q));x=N(T,u) if not any(w) else val(a)+val(b) if op=='A' else val(a)*b
            out.append(x+sum((g*P0 for g,P0 in zip(q,P) if g),T.zero));delta.append(q0)
        elif any(w):out.append(val(a)+val(b) if op=='A' else val(a)*b);delta.append(w)
        else:out.append(N(T,u));delta.append(zero)
    rst={};m=0;t=0;z=0
    for i,w in jobs.items():
        x=orig[i];got=amp(x);v=tuple(a-b for a,b in zip(w,got));rst[i]=v
        h,V,b=tag[i]
        if h in ('triangle','triangle_cube') and all(src.ord(u) for u in V):
            t+=1;m+=any(v)
        z+=not any(v) and any(w);O[i]=val(x).x
    return rst,dict(beta_shift=[str(x) for x in beta_q],restore=restore,beta_columns=len(inj),restored_nodes=len(kept_zero),
                    pure_matched=t-m,pure_residual=m,updates_absorbed=z,residual_terms=sum(any(v) for v in rst.values()))

def field_test(d,raw,p,source):
    from evaluate_mod_fmm import clone,live
    assert p>3 and all(p%q for q in range(2,math.isqrt(p)+1)) and d%p not in (0,1,2)
    s,T,O,W,sy,fr=raw;a,b,c=s
    A,V=zip(*(clone(t,o,p) for t,o in zip(T,O)))
    W0=[A[0].val(w) for w in W]
    I=[i for i in range(len(W)) if W0[i] and all(q[i] for q in V)]
    V=[[q[i] for i in I] for q in V];W0=[W0[i] for i in I]
    Z,ZZ,_=weighted_adjoint(A[2],V[2],W0,[False]*len(I),set(),F(d-2))
    Y,YY=clone(Z,ZZ,p)
    rng=random.Random(6319431+d+p)
    for it in range(3):
        q=[[rng.randrange(p) for _ in range(t.n)] for t in A[:2]]
        L,R=[t.evaluate(y,o) for t,y,o in zip(A,q,V)]
        U=Y.evaluate([x*y%p for x,y in zip(L,R,strict=True)],YY)
        E=[sum(q[0][i*b+j]*q[1][j*c+k] for j in range(b))%p for k in range(c) for i in range(a)]
        assert U==E
    d0=dict(d=d,prime=p,source=source,shape=s,certified_rank_upper=len(W),visible_nonzero=len(I),
            linear_total=sum(sum(live(t,o)[1].values()) for t,o in zip((A[0],A[1],Y),(V[0],V[1],YY))),
            exact_dense_output_checks=3*a*c)
    Path(f'B60-E-DENSE-FIELD{p}-d{d}.json').write_text(json.dumps(d0,indent=2)+'\n');print(d0)
    return d0

def physical_vector(d,p):
    A=axes(d);A[0].pop(0)
    def orbit(t):
        H={}
        return tuple((a,v if v<6 else H.setdefault(v,6+len(H))) for a,v in t)
    path=HERE/'B60-E-PHYSICAL-SHIFT-QM.json'
    if path.exists():
        S=next(x for x in json.loads(path.read_text()) if x['mode']==p)
        data=[(t,F(str(sympify(w).subs(Symbol('m'),d-6)))) for t,w in S['physical_orbits']]
    else:
        path=HERE/f'B60-PIVOT-QUOTIENT-PROJECTION-d{d}-mode{p}.json'
        if not path.exists():return None,None
        data=[(t,F(w)) for t,w in json.loads(path.read_text())['best']['guesses']]
    V={tuple(tuple(a) for a in t):w for t,w in data}
    return [V.get(orbit(k),F(0)) for k in product(A[p],A[(p+1)%3])],path.name

def physical_perturb(d,T,O,orig,p,tag,jobs,P,full=False):
    """Apply a low-support physical input translation and patch exact residuals."""
    x,path=physical_vector(d,p)
    if x is None:return jobs,None
    n=T.n;assert len(x)==n;support=sum(bool(q) for q in x)
    shift=[F(0),*x]
    code=T.code.copy()
    # Rebuild small original pivot forms directly, so their unshifted
    # subtrees do not force old partial circuits to stay live as well.
    original_pivots=list(P)
    if full:
        row0=rows(T);G=defaultdict(list)
        for k,c in row0(P[0].x).items():G[abs(c)].append(T.atom(k) if c>0 else -T.atom(k))
        P[0]=sum((c*sum(A,T.zero) for c,A in G.items()),T.zero)
    out=[T.zero,*[T.atom(k)+shift[k+1]*P[0] for k in range(n)]]
    def val(i):return out[i] if i>=0 else -out[-i]
    def amp(i):return shift[i] if i>=0 else -shift[-i]
    for i,(op,a,b) in enumerate(code[n+1:],n+1):
        q=amp(a)+amp(b) if op=='A' else amp(a)*b
        out.append((val(a)+val(b) if op=='A' else val(a)*b) if (full or q) else N(T,i));shift.append(q)
    if full:
        for i in range(1,len(P)):
            t=original_pivots[i].x;P[i]=val(t)-amp(t)*P[0]
    new={};miss=Counter();done=0
    for i,w in jobs.items():
        x=orig[i];assert abs(x)<len(out);t=amp(x)
        nv=(w[0]-t,*w[1:]);O[i]=val(x).x;new[i]=nv
        if any(nv):miss[len({v for v in tag[i][1] if 5<=v<d-1})]+=1
        elif any(w):done+=1
    return new,dict(physical_support=support,absorbed_entirely=done,residual_by_degree=dict(miss),
                    residual_terms=sum(miss.values()),source=path)

def pullback_residual(d,T,O,p,jobs,P,force_auxiliary=False):
    assert p==2 and len(P)==1
    x,_=physical_vector(d,p);assert len(x)==T.n
    r=rows(T)(P[0].x);q=1+sum(a*x[i] for i,a in r.items());D=T.evaluate(x,O)
    residual={i:w[0]-D[i] for i,w in jobs.items() if w[0]!=D[i]}
    if not q or force_auxiliary:
        J={i:(F(0),) for i in jobs};side=(x,r,residual);n=len(residual)
    else:
        J={i:(residual.get(i,F(0))/q,) for i in jobs};side=(x,r,None);n=len(residual)
    return J,side,dict(scale_factor=str(q),physical_support=sum(bool(q) for q in x),
                           adjoint_pivot_support=len(r),residual_terms=n)

def extended_auxiliary(T,O):
    U=Tape(T.n+1);L=[U.zero,*[U.atom(k) for k in range(T.n)]]
    def val(i):return L[i] if i>=0 else -L[-i]
    for op,a,b in T.code[1+T.n:]:L.append(val(a)+val(b) if op=='A' else val(a)*b)
    return U,[val(i).x for i in O],U.atom(T.n)

def apply_pullback(A,O,side,residual_weights):
    x,P,R=side
    extra=N(A,O[-1]) if R=='auxiliary' else A.zero
    if R=='auxiliary':O=O[:-1]
    H=defaultdict(list)
    for i,c in enumerate(x):
        if c:H[abs(c)].append(N(A,O[i]) if c>0 else -N(A,O[i]))
    z=sum((a*sum(V,A.zero) for a,V in H.items()),A.zero)
    if R not in (None,'auxiliary'):
        C=defaultdict(list)
        for i,q in enumerate(residual_weights):
            if q:C[abs(q)].append(A.atom(i) if q>0 else -A.atom(i))
        z+=sum((a*sum(V,A.zero) for a,V in C.items()),A.zero)
    z+=extra
    return [(N(A,o)+P.get(i,F(0))*z).x for i,o in enumerate(O)]

def verify_pullback(raw,side,d):
    s,T,O,W,sy,fr=raw;a,b,c=s;R={}
    src=[]
    for p in (0,1,2):
        X,Y,Z,_=merge(T[p],O[p],False)
        src.append(((T[p],O[p],[F(1)]*len(W)),(X,Y,Z)))
    best=None
    for z in ((0,0,0),(1,1,1),(1,0,1),(1,1,0),(0,1,1)):
        L,R0,Q=[src[i][x] for i,x in enumerate(z)]
        D=[sum(t.live(o)[1].values()) for t,o,w in (L,R0)]
        V=[w*x*y*z for w,x,y,z in zip(W,L[2],R0[2],Q[2],strict=True)]
        for m in ('one','small','target'):
            A,ao=synth(Q[0],Q[1],V,m);before=sum(A.live(ao)[1].values())
            coef=[v*x*y for v,x,y in zip(side[2],L[2],R0[2],strict=True)] if side[2] not in (None,'auxiliary') else None
            Y=apply_pullback(A,ao,side,coef);after=sum(A.live(Y)[1].values())
            tag=''.join(map(str,z))+'-'+m;q=sum(D)+after
            R[tag]=dict(linear=q,output_before_pullback=before,output_after_pullback=after,pullback_gates=after-before,phase=D+[after])
            if best is None or q<best[0]:best=q,tag,L,R0,A,Y
    q,tag,L,R0,A,Y=best;rng=random.Random(63191)
    for it in range(3):
        x=[F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(L[0].n)]
        v=[F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(R0[0].n)]
        z=[u*v0 for u,v0 in zip(L[0].evaluate(x,L[1]),R0[0].evaluate(v,R0[1]),strict=True)]
        assert A.evaluate(z,Y)==[sum(x[i*b+j]*v[j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
    return dict(shape=s,products=len(W),linear=q,best=tag,dense_output_checks=3*a*c,
                phase=R[tag]['phase'],modes=R)

def compile(d=19,subset=False,lift=False,fold=False,portfolio=False,depth=3,beta=None,archive=True,symbolic=False,field=None,physical=False,pullback=False,auxiliary=False,physical_full=False):
    base=ASTRA_E/f'E20-B1-rational-pair-kernel-certification-d{d}-from1000000007.json'
    if symbolic:
        base=ASTRA_E/'E20-B1-symbolic-compatibility.json';proof=json.loads(base.read_text());assert proof['domain']=='d>=13'
        E0=json.loads((ASTRA_E/'E20-B1-symbolic-extra-pair-kernels.json').read_text())['relations']
        E0 += [json.loads((ASTRA_E/f'E20-B1-symbolic-extra-pair-kernel-{x}.json').read_text()) for x in ('j1-index2','j2-index0')]
        proof['verified']=[dict(mode=x['mode'],coefficients=[(tag,str(sympify(c).subs(Symbol('m'),d-6)))
                                                for tag,c in x['raw_weight_absorbed_relation']]) for x in E0]
    else:proof=json.loads(base.read_text())
    R={};form=Source.form
    def see(self,t,p):R[p]=self;return form(self,t,p)
    if lift or beta is not None:Source.form=see
    try:shape,T,O,W,tags,S=data(d)
    finally:Source.form=form
    all_tags={i:t for i,t in zip(S,tags,strict=True)}
    source={i:marked(t,d,0)[0] for i,t in zip(S,tags,strict=True)};retain=set(S)
    relations={}
    for q in proof['verified']:
        j=q['mode'];C={(x[0],tuple(x[1]),x[2]):F(c) for x,c in q['coefficients']}
        if not subset or len(C)==22:relations.setdefault(j,[]).append(C)
    if symbolic:
        K0={t:i for i,t in source.items() if not any(x>=6 for x in t[1])}
        proof['pivots']=[dict(mode=p,old_index=K0[(t[0],tuple(t[1]),t[2])])
                         for p,X in ((1,proof['first_axis_pivots']),(2,[proof['other_axis']])) for t in X]
    changes=[];side=None
    for j in (1,2,0):
        C=relations.get(j,[])
        if not C:continue
        L=[r['old_index'] for r in proof['pivots'] if r['mode']==j]
        if subset:L=[k for k in L if source[k][0]=='boundary' and source[k][1]==(1,) and source[k][2] in (8,11)]
        assert len(L)==len(C),L
        G0=Matrix([[C1.get(source[k],F(0)) for k in L] for C1 in C]).inv()
        G=[[F(str(G0[l,h])) for h in range(len(C))] for l in range(len(C))]
        D=[N(T[j],O[j][k]) for k in L];retain.difference_update(L)
        for k in L:assert k in S
        info=[];jobs={i:[F(0)]*len(L) for i in retain};orig=O[j].copy()
        for l,u in enumerate(L):
            p=Counter();H=Counter()
            for i in sorted(retain):
                z=sum((G[l][h]*C[h].get(source[i],F(0)) for h in range(len(C))),F(0))
                if not z:continue
                q=-z if symbolic else -(z*W[u]/W[i])
                T0=source[i];p[(T0[0],sum(x>=6 for x in T0[1]))]+=1;H[q]+=1
                jobs[i][l]=q
            info.append(dict(pivot=list(source[u]),source_index=u,touched=sum(H.values()),categories=[(*k,v) for k,v in sorted(p.items())],
                             coefficients=[(str(k),v) for k,v in sorted(H.items())]))
        info_lift=None;handled=set();info_beta=None
        if pullback and j==2:
            jobs,side,info_beta=pullback_residual(d,T[j],O[j],j,jobs,D,force_auxiliary=auxiliary)
            if auxiliary:
                assert side is not None and side[2] is not None
                v,p,S=side;side=(v,p,'auxiliary')
                T1=list(T);O1=list(O);T1[j],O1[j],extra=extended_auxiliary(T[j],O[j]);T,O=T1,O1
                jobs={i:(S.get(i,F(0)),) for i in jobs};D=[extra];info_beta['uses_auxiliary_coordinate']=True
        if physical and (j==1 or not pullback):jobs,info_beta=physical_perturb(d,T[j],O[j],orig,j,all_tags,jobs,D,full=physical_full)
        if beta is not None:jobs,info_beta=beta_perturb(d,T[j],O[j],orig,j,all_tags,jobs,D,R,beta)
        if lift and beta is None and not physical and not (pullback and j==2) and any(all_tags[i][0] in ('triangle','triangle_cube') and all(R[j].ord(a) for a in all_tags[i][1])
                        and any(w) for i,w in jobs.items()):
            # Include all eight terms for every shifted directed cube, even
            # those with zero offset. Unshifted pure terms are left intact.
            handled,info_lift=lift_cube_updates(d,T[j],O[j],orig,j,all_tags,jobs,D,R)
        info_fold=None
        if fold:info_fold=fold_offsets(T[j],O[j],retain,{i:w for i,w in jobs.items() if i not in handled},D,depth=depth)
        else:
            for i,w in jobs.items():
                if i not in handled and any(w):O[j][i]=(N(T[j],O[j][i])+sum((q*x for q,x in zip(w,D) if q),T[j].zero)).x
        changes.append(dict(mode=j,pivots=info,lift=info_lift,fold=info_fold,beta=info_beta))
    J=sorted(retain);Y=[[o[i] for i in J] for o in O];V=[W[i] for i in J]
    raw=(shape,T,Y,V,[False]*len(V),set())
    if side is not None:
        assert not portfolio and field is None
        if side[2] not in (None,'auxiliary'):
            x,r,D0=side
            side=(x,r,[W[i]*D0.get(i,F(0)) for i in J])
    print('patch',d,subset,changes,flush=True)
    if field is not None:return field_test(d,raw,field,base.name)
    label=('sparse2' if subset else 'cumulative4')+('-uniform' if symbolic else '')+('-lift' if lift else '')+('-fold' if fold else '')+('-beta'+beta if beta is not None else '')+('-physical' if physical else '')+('-full' if physical_full else '')+('-pullback' if pullback else '')+('-auxiliary' if auxiliary else '')
    obj=verify_pullback(raw,side,d) if side else cropped(raw,d,[set(),set(),set()],'merge',3,False,
                catalog=None if subset or not archive else 'x'.join(map(str,shape))+f'_m{len(V)}_Q_B60_Epair-compiled-'+label+'.txt.gz')
    assert obj['products']==len(V)
    out=dict(d=d,source_rank=len(S),rank_reduction=len(S)-len(V),source=base.name,changes=changes,profile=obj)
    Path(f'B60-E-PAIR-COMPILED-d{d}-{label}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out,flush=True);gc.collect()
    if portfolio:
        from optimize_weight_gauge import run
        run(d,'B60-E-'+label,('one','small','max'),False,raw)

if __name__=='__main__':compile(int(sys.argv[1]) if len(sys.argv)>1 and not sys.argv[1].startswith('-') else 19,'--subset' in sys.argv,'--lift' in sys.argv,'--fold' in sys.argv, '--portfolio' in sys.argv, int(next((x.split('=',1)[1] for x in sys.argv if x.startswith('--depth=')),3)),next((x.split('=',1)[1] for x in sys.argv if x.startswith('--beta=')),None),'--no-archive' not in sys.argv,'--symbolic' in sys.argv,next((int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--field=')),None),'--physical' in sys.argv,'--pullback' in sys.argv or '--auxiliary' in sys.argv,'--auxiliary' in sys.argv,'--physical-full' in sys.argv)
