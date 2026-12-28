#!/usr/bin/env python3
"""Exact finite controls: integer chains, actual sparse tensors, Laurent isotopes."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json

counts=Counter()

def ck(test, tag):
    assert test, tag
    counts[tag]+=1

def add_chain(dst, src, scale=1):
    for e,v in src.items():
        dst[e]+=scale*v
        if not dst[e]: del dst[e]
    return dst

def edge(u,v):
    if u==v: return Counter()
    return Counter({tuple(sorted((u,v))): 1 if u<v else -1})

def cycle(xs):
    ans=Counter()
    for u,v in zip(xs,xs[1:]+xs[:1]): add_chain(ans,edge(u,v))
    return ans

def evaluate(c, w):
    return sum(a*w[e] for e,a in c.items())

def put(w,u,v,a):
    if u==v:
        ck(a==0,"collapsed_edge")
        return
    e=tuple(sorted((u,v)))
    a=a if u<v else -a
    ck(e not in w or w[e]==a,"compatible_edge_assignments")
    w[e]=a

def get(w,u,v):
    return 0 if u==v else w[tuple(sorted((u,v)))]*(1 if u<v else -1)

def orient_face(F,abc,scale):
    key=tuple(sorted(abc))
    a,b,c=abc
    sign=(-1)**sum(x>y for i,x in enumerate(abc) for y in abc[i+1:])
    F[key]+=scale*sign
    if not F[key]: del F[key]

def boundary(F):
    d=Counter()
    for abc,w in F.items(): add_chain(d,cycle(list(abc)),w)
    return d

def construct(m):
    C=[list(range(3*i,3*i+3)) for i in range(m+1)]
    D=[list(range(3*(m+1)+6*i,3*(m+1)+6*i+6)) for i in range(m)]
    old_w={}
    faces=set()
    rel=Counter()
    for i,c in enumerate(C):
        for j in range(3): put(old_w,c[j],c[(j+1)%3],2**i if j==0 else 0)
    for i,d in enumerate(D):
        images=[[C[i][j%3] for j in range(6)],
                [C[i+1][j//2] for j in range(6)]]
        for j in range(6):
            put(old_w,d[j],d[(j+1)%6],get(old_w,images[0][j],images[0][(j+1)%6]))
        local=[]
        for a in images:
            led=[0]
            for j in range(6):
                led.append(led[-1]+get(old_w,a[j],a[(j+1)%6])-get(old_w,d[j],d[(j+1)%6]))
            ck(led[0]==led[-1],"cylinder_period")
            F=Counter()
            for j in range(6):
                k=(j+1)%6
                put(old_w,d[j],a[j],led[j])
                put(old_w,d[j],a[k],get(old_w,d[j],d[k])+led[k])
                f=(d[j],d[k],a[k])
                orient_face(F,f,1)
                faces.add(tuple(sorted(f)))
                if a[j]!=a[k]:
                    f=(d[j],a[j],a[k])
                    orient_face(F,f,-1)
                    faces.add(tuple(sorted(f)))
            want=cycle(d)
            # actual collapsed/repeated target sequence, not a scalar assumption
            add_chain(want,cycle(a),-1)
            ck(boundary(F)==want,"cylinder_integral_chain_boundary")
            for f in F: ck(evaluate(cycle(list(f)),old_w)==0,"old_face_period")
            local.append(F)
        add_chain(rel,local[0],2**(m-1-i))
        add_chain(rel,local[1],-2**(m-1-i))
    want=cycle(C[m]);add_chain(want,cycle(C[0]),-2**m)
    ck(boundary(rel)==want,"old_period_doubling_chain")
    ck(len(faces)==21*m,"old_face_count")
    F0=tuple(C[0])
    faces.add(F0)
    simp=[(i,) for i in range(9*m+3)]+sorted(old_w)+sorted(faces)
    idx={s:i for i,s in enumerate(simp)}
    core=len(simp)
    ed=set()
    tri=set()
    for f in sorted(faces):
        for vv in f:
            a=idx[(vv,)]; c=idx[f];ed.add((a,c))
            for ee in combinations(f,2):
                if vv in ee:
                    b=idx[ee]
                    ed.update(((a,b),(b,c)))
                    tri.add((a,b,c))
    # includes every old edge even if not in a face (here all are).
    for ee in old_w:
        for v in ee: ed.add((idx[(v,)],idx[ee]))
    sub_w={}
    for (a,b),v in old_w.items():
        put(sub_w,idx[(a,)],idx[(a,b)],0)
        put(sub_w,idx[(a,b)],idx[(b,)],v)
    def sub_boundary(a,b,c):
        return [idx[(a,)],idx[tuple(sorted((a,b)))],idx[(b,)],
                idx[tuple(sorted((b,c)))],idx[(c,)],idx[tuple(sorted((c,a)))]]
    def subdivide(F):
        out=Counter()
        for f,coef in F.items():
            B=sub_boundary(*f);z=idx[f]
            for x,y in zip(B,B[1:]+B[:1]): orient_face(out,(x,y,z),coef)
        return out
    def sub_cycle(xs):
        a=[]
        for x,y in zip(xs,xs[1:]+xs[:1]):
            a.extend([idx[(x,)],idx[tuple(sorted((x,y)))]])
        return cycle(a)
    Fstar=(idx[(C[0][0],)],idx[tuple(C[0][:2])],idx[F0])
    for f in faces:
        B=sub_boundary(*f)
        if f==F0: B=B[1:]+B[:1]
        z=idx[f];a=0
        for j,x in enumerate(B):
            put(sub_w,x,z,a)
            k=(j+1)%6
            a-=get(sub_w,x,B[k])
        ck(a==( -1 if f==F0 else 0),"radial_extension")
    ck(set(sub_w)==ed,"full_directed_cochain")
    for f in tri: ck(evaluate(cycle(list(f)),sub_w)==(f==Fstar),"physical_face_valuation")
    total=Counter(rel);add_chain(total,Counter({F0:1}),2**m)
    sub=subdivide(total)
    ck(sub[Fstar]==2**m,"missing_face_chain_coefficient")
    del sub[Fstar]
    want=sub_cycle(C[m]);add_chain(want,cycle(list(Fstar)),-2**m)
    ck(boundary(sub)==want,"arbitrary_cochain_forcing_chain")
    ck(evaluate(sub_cycle(C[m]),sub_w)==2**m,"long_cycle_period")
    # Rigid anchor graph, all directed arrows, and actual longest path count.
    vertices=2*core+5
    es=set(ed)|{(core+j,core+j+1) for j in range(core+4)}|{(i,core+i+4) for i in range(core)}
    out=defaultdict(list)
    for a,b in es:
        ck(a<b,"dag_actual_edge")
        out[a].append(b)
    length=[0]*vertices; number=[1]*vertices; nextv=[None]*vertices
    for a in range(vertices-1,-1,-1):
        for b in out[a]:
            L=1+length[b]
            if L>length[a]:length[a]=L;number[a]=number[b];nextv[a]=b
            elif L==length[a]:number[a]+=number[b]
    mx=max(length);starts=[i for i in range(vertices) if length[i]==mx]
    ck(mx==core+4 and starts==[core] and number[core]==1,"unique_longest_anchor")
    path=[];a=core
    while a is not None:path.append(a);a=nextv[a]
    ck(path==list(range(core,vertices)),"actual_anchor_path")
    for i in range(core): ck([j for j in out[i] if j>=core]==[core+i+4],"distinct_anchor_tags")
    # Literal source and target multiplication table.
    arrows={e:vertices+j for j,e in enumerate(sorted(es))}
    N=vertices+len(es)
    S={(i,i):i for i in range(vertices)}
    for (a,b),j in arrows.items():
        S[a,j]=j;S[j,b]=j
    for a,b,c in tri:S[arrows[a,b],arrows[b,c]]=arrows[a,c]
    aa,bb,cc=Fstar;deleted=(arrows[aa,bb],arrows[bb,cc])
    B=dict(S);del B[deleted]
    ck(len(S)==vertices+2*len(es)+len(tri),"literal_source_support")
    ck(set(S)-set(B)=={deleted},"one_coefficient_difference")
    for tbl in (S,B):
        byfirst=defaultdict(list);bysecond=defaultdict(list)
        for (a,b),c in tbl.items():
            byfirst[a].append((b,c));bysecond[b].append((a,c))
        lhs={};rhs={}
        for (a,b),c in tbl.items():
            for d,e in byfirst[c]: lhs[a,b,d]=e
            for z,e in bysecond[c]:rhs[z,a,b]=e
        ck(lhs==rhs,"literal_associative_multiplication")
        for (a,b,c),d in lhs.items():
            ck(not(a>=vertices and b>=vertices and c>=vertices),"actual_radical_cube_zero")
        for j in range(N):
            ck([(i,x) for i,x in bysecond[j] if i<vertices]==[(j if j<vertices else next(e[0] for e,k in arrows.items() if k==j),j)],"physical_left_unit")
            ck([(i,x) for i,x in byfirst[j] if i<vertices]==[(j if j<vertices else next(e[1] for e,k in arrows.items() if k==j),j)],"physical_right_unit")
        for (a,b),c in tbl.items():
            ck(c<N,"literal_sparse_term")
    w=[0]*N
    for e,j in arrows.items():w[j]=sub_w.get(e,0)
    for (a,b),c in S.items():
        ck(w[a]+w[b]-w[c]==((a,b)==deleted),"literal_diagonal_orbit_term")
    q=max(w)-2*min(w)
    ck(q>=0 and 48*q>=2**m and q<=100*2**m,"order_budget")
    return {"m":m,"N":N,"core_vertices":core,"all_vertices":vertices,
            "arrows":len(es),"retained_faces":len(tri)-1,"nonzeros":len(S),
            "chain_support":len(sub),"max_chain_coefficient":max(map(abs,sub.values())),
            "diagonal_w_min":min(w),"diagonal_w_max":max(w),"diagonal_q":q,
            "lower_ceiling":(2**m+47)//48}

# Tiny exact Laurent polynomial and vector algebra, no floating point or CAS.
# The same physical non-diagonal witnesses are tested in char 0,2,3,5,101.
def isotope_fixture(p,h):
    def norm(x):return x if p==0 else x%p
    def T(e=0,c=1):return {e:norm(c)} if norm(c) else {}
    Z={}
    def plus(a,b):
        x=dict(a)
        for e,v in b.items():
            c=norm(x.get(e,0)+v)
            if c:x[e]=c
            elif e in x:del x[e]
        return x
    def neg(a):return {e:norm(-v) for e,v in a.items()}
    def times(a,b):
        x={}
        for e,v in a.items():
            for f,w in b.items():x=plus(x,T(e+f,v*w))
        return x
    def val(a):return min(a) if a else 10**9
    n=6
    terms={(0,0):0,(1,1):1,(2,2):2,(0,3):3,(3,1):3,(1,4):4,(4,2):4,(0,5):5,(5,2):5,(3,4):5}
    unit=[T(),T(),T(),Z,Z,Z]
    basis=[[T() if i==j else Z for i in range(n)] for j in range(n)]
    def va(x,y):return [plus(a,b) for a,b in zip(x,y)]
    def vn(x):return [neg(a) for a in x]
    def vs(a,x):return [times(a,v) for v in x]
    def mul(x,y):
        z=[{} for _ in range(n)]
        for (a,b),c in terms.items():z[c]=plus(z[c],times(x[a],y[b]))
        return z
    def invunit(x):
        j=va(x,vn(unit))
        ck(j[:3]==[Z]*3 and mul(mul(j,j),j)==[Z]*6,"physical_nilpotent_inverse")
        ans=va(va(unit,vn(j)),mul(j,j))
        ck(mul(x,ans)==unit and mul(ans,x)==unit,"physical_laurent_unit_inverse")
        return ans
    def apply(A,x):
        z=[{} for _ in range(n)]
        for j in range(n):z=va(z,vs(x[j],A[j]))
        return z
    def mat(f):return [f(e) for e in basis]
    def comp(A,B):return [apply(A,b) for b in B]
    def scale(a,A):return [vs(a,x) for x in A]
    def lmat(x):return mat(lambda y:mul(x,y))
    def rmat(x):return mat(lambda y:mul(y,x))
    def mv(A):return min(val(v) for x in A for v in x)
    def check_inverse(A,B):
        ck(comp(A,B)==basis and comp(B,A)==basis,"literal_laurent_matrix_inverse")
    def cmat(u):
        ui=invunit(u)
        return mat(lambda x:mul(mul(u,x),ui))
    # regular unit-preserving near-identity change of normal coordinates
    def shear(i,j,s):
        A=[[dict(x) for x in e] for e in basis]
        A[j][i]=s
        Ai=[[dict(x) for x in e] for e in basis];Ai[j][i]=neg(s)
        check_inverse(A,Ai); ck(apply(A,unit)==unit,"unit_preserving_shear")
        return A,Ai
    M,Mi=shear(4,3,T(h,2))
    V,Vi=shear(0,5,T(h,3))
    W,Wi=shear(5,4,T(2*h,1))
    w=[0,0,0,2*h,3*h,4*h]
    G=[vs(T(w[j]),basis[j]) for j in range(n)]
    Gi=[vs(T(-w[j]),basis[j]) for j in range(n)]
    check_inverse(G,Gi)
    u=va(unit,va(vs(T(-2*h),basis[3]),vs(T(-h,2),basis[4])))
    ui=invunit(u)
    # Choose a deliberately non-diagonal isomorphism H0 to the fixed source.
    H0=comp(cmat(ui),comp(G,M))
    H0i=comp(Mi,comp(Gi,cmat(u)))
    check_inverse(H0,H0i)
    a0=va(unit,va(vs(T(-h,3),basis[3]),vs(T(h),basis[4])))
    b0=va(unit,va(vs(T(-2*h),basis[4]),vs(T(-h),basis[5])))
    ai0=invunit(a0);bi0=invunit(b0);ab=mul(a0,b0);abi=mul(bi0,ai0)
    P0=comp(lmat(ab),comp(rmat(bi0),comp(H0,V)))
    Q0=comp(lmat(b0),comp(H0,W))
    C0=comp(H0i,lmat(abi))
    ap,aq,ac=map(mv,(P0,Q0,C0));q=-(ap+aq+ac)
    P=scale(T(-ap),P0);Q=scale(T(-aq),Q0);R=scale(T(-ac),C0)
    C=scale(T(-q),R)
    Pi=scale(T(ap),comp(Vi,comp(H0i,comp(rmat(b0),lmat(abi)))))
    Qi=scale(T(aq),comp(Wi,comp(H0i,lmat(bi0))))
    Ri=scale(T(ac),comp(lmat(ab),H0))
    Ci=scale(T(q),Ri)
    for X,Xi in ((P,Pi),(Q,Qi),(R,Ri),(C,Ci)):
        check_inverse(X,Xi)
    ck(min(map(mv,(P,Q,R)))>=0 and min(map(mv,(Pi,Qi,Ri)))>=-q,"actual_flatten_inverse_pole")
    ck(mv(C)>=-q and mv(Ci)>=0,"actual_output_pole")
    def mt(x,y):return apply(C,mul(apply(P,x),apply(Q,y)))
    def target(x,y):
        return apply(Mi,apply(Gi,mul(apply(G,apply(M,x)),apply(G,apply(M,y)))))
    L=mat(lambda y:mt(unit,y));D=mat(lambda x:mt(x,unit))
    ck(L==W and D==V,"physical_nearunit_maps")
    a=apply(P,unit);b=apply(Q,unit)
    ai=scale(T(ap),lmat(ai0))[0] # overwritten by actual scalar-rescaled inverse vectors
    ai=vs(T(ap),ai0);bi=vs(T(aq),bi0)
    ck(mul(a,ai)==unit and mul(b,bi)==unit,"actual_isotope_unit_inverse")
    ck(min(val(v) for v in ai+bi)>=-q,"actual_isotope_unit_poles")
    H=comp(lmat(mul(bi,ai)),Ci)
    Hi=comp(C,lmat(mul(a,b)))
    ck(H==H0 and Hi==H0i,"physical_normalization_maps")
    ck(mv(H)>=-2*q and mv(Hi)>=-q,"physical_normalization_poles")
    for x,y in product(basis,repeat=2):
        actual=mt(apply(Vi,x),apply(Wi,y))
        ck(actual==target(x,y),"physical_normalized_product")
        ck(apply(H,actual)==mul(apply(H,x),apply(H,y)),"actual_isomorphism_product")
        B=[dict(z) for z in mul(x,y)]
        # only removed arrow product differs at constant order
        if x==basis[3] and y==basis[4]:B=[Z]*n
        ck(min(val(v) for v in va(actual,vn(B)))>=h,"actual_special_fiber")
    ev=[apply(Mi,basis[i]) for i in range(3)]
    f=[apply(H,e) for e in ev]
    U=[{} for _ in range(n)]
    for i in range(3):U=va(U,mul(basis[i],f[i]))
    Ui=invunit(U)
    ck(min(val(v) for v in U)>=-2*q and min(val(v) for v in Ui)>=-4*q,"actual_conjugating_element_poles")
    Hhat=comp(cmat(U),H);Hhati=comp(Hi,cmat(Ui))
    check_inverse(Hhat,Hhati)
    ck(mv(Hhat)>=-8*q and mv(Hhati)>=-7*q,"actual_rigid_isomorphism_poles")
    for i in range(3):ck(apply(Hhat,ev[i])==basis[i],"actual_idempotent_conjugation")
    # physical lifted arrow obtained by compressing old basis on both sides
    scal=[]
    for j,(i,k) in enumerate(((0,1),(1,2),(0,2)),3):
        lift=target(target(ev[i],basis[j]),ev[k])
        y=apply(Hhat,lift)
        ck(y[j] and all(not z for ell,z in enumerate(y) if ell!=j),"actual_one_dimensional_corner")
        s=val(y[j]);scal.append(s)
        ck(-8*q<=s<=7*q,"actual_edge_pole")
    ck(scal[0]+scal[1]-scal[2]>=h,"actual_missing_face_pole")
    return {"characteristic":p,"precision":h,"integral_q":q,"H_pole":-mv(H),
            "Hinv_pole":-mv(Hi),"Hhat_pole":-mv(Hhat),"edge_valuations":scal}

if __name__=="__main__":
    cases=[construct(m) for m in (1,2,3,4,5,6,8,10,12,16,24,32)]
    iso=[isotope_fixture(p,h) for p in (0,2,3,5,101) for h in (1,2,4)]
    print(json.dumps({"complexes":cases,"isotopes":iso,"checks":dict(sorted(counts.items())),"total_checks":sum(counts.values())},sort_keys=True,indent=2))
