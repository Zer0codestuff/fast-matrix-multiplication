#!/usr/bin/env python3
"""Deterministic exact finite controls for the continuous additive collision proof."""
from fractions import Fraction as Q
from itertools import product
import json
from collections import Counter

C=Counter()
ZERO, ONE, HALF = Q(0), Q(1), Q(1,2)
GRID=tuple(Q(i,2) for i in range(-2,3))

def check(p,key):
    if not p: raise AssertionError(key)
    C[key]+=1

def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def minus(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(a,s): return tuple(s*x for x in a)
def lerp(a,b,s): return plus(scale(a,1-s),scale(b,s))
def sup(a): return max(map(abs,a),default=ZERO)
def tnode(d,i): return HALF+Q(i,2*d)
def target(x,t):
    d=len(x)
    b=min(ONE,2*(1-sup(x)))
    if t<=HALF: return (1-2*t)*b+2*t
    r=2*d*(t-HALF)
    i=min(d,int(r))
    def val(j): return ONE if j==0 else (1+max(-ONE,min(ONE,2*x[j-1])))/2
    return val(i) if i==d else (1-r+i)*val(i)+(r-i)*val(i+1)

def assert_collision(A,B,x,t,y,s,key):
    check(sup(x)<=1 and sup(y)<=1 and 0<=t<=1 and 0<=s<=1,key+'_domain')
    check(plus(A(x),B(t))==plus(A(y),B(s)),key+'_latent_equality')
    check({target(x,t),target(y,s)}=={ZERO,ONE},key+'_binary_gap')
    C[key]+=1

def pl_eval(grid,vals,t):
    for i in range(len(grid)-1):
        if grid[i]<=t<=grid[i+1]:
            return lerp(vals[i],vals[i+1],(t-grid[i])/(grid[i+1]-grid[i]))
    raise AssertionError('PL evaluation domain')

# Literal target checks on rational witnesses in dimensions 1..16.
for d in range(1,17):
    pts=[(ZERO,)*d,(HALF,)*d,(-HALF,)*d,(ONE,)*d,(-ONE,)*d]
    for j in range(d):
        for a in GRID:
            x=[ZERO]*d; x[j]=a; pts.append(tuple(x))
    for seed in range(60):
        pts.append(tuple(Q(((seed+3)*(j+5)*17+23*j*j)%41-20,20) for j in range(d)))
    for x in pts:
        for t in (ZERO,Q(1,8),Q(1,4),Q(3,8),HALF):
            check(0<=target(x,t)<=1,'target_range')
            if sup(x)<=HALF: check(target(x,t)==1,'plateau_all_main_times')
        check(target(x,HALF)==1,'uniform_terminal_slice')
        if sup(x)==1: check(target(x,ZERO)==0,'outer_boundary_zero')
        for i in range(1,d+1):
            t=tnode(d,i)
            check(target(x,t)==(1+max(-ONE,min(ONE,2*x[i-1])))/2,'decoder_node')
            if abs(x[i-1])>=HALF:
                check(target(x,t)==(ONE if x[i-1]>0 else ZERO),'saturated_decoder')
            m=(tnode(d,i-1)+t)/2
            check(target(x,m)==(target(x,tnode(d,i-1))+target(x,t))/2,'context_exact_interpolation')

# Scalar PL: exhaustive five vertices, then every 3-vertex main context path.
def inv_scalar(ys,z,indices):
    for i in indices:
        a,b=ys[i],ys[i+1]
        if min(a,b)<=z<=max(a,b):
            q=ZERO if a==b else (z-a)/(b-a)
            return (GRID[i]+q*(GRID[i+1]-GRID[i]),)
    raise AssertionError('inverse scalar')

bt=(ZERO,Q(1,4),HALF,ONE)
for raw in product(range(-2,3),repeat=5):
    ys=tuple(map(Q,raw)); A=lambda x,ys=ys:pl_eval(GRID,tuple((v,) for v in ys),x[0])
    left=(min(ys[:2]),max(ys[:2])); right=(min(ys[3:]),max(ys[3:]))
    if max(left[0],right[0])<=min(left[1],right[1]):
        z=max(left[0],right[0]); x=inv_scalar(ys,z,[0]); y=inv_scalar(ys,z,[3])
        assert_collision(A,lambda t:(ZERO,),x,ONE,y,ONE,'scalar_decoder_collision')
        continue
    if left[1]<right[0]: z=(left[1]+right[0])/2
    else: z=(right[1]+left[0])/2
    x0=inv_scalar(ys,z,[1,2]); check(sup(x0)<HALF,'scalar_degree_plateau')
    check(min(ys[0],ys[-1])<z<max(ys[0],ys[-1]),'scalar_degree_nonzero')
    for p,q in product(range(-3,4),repeat=2):
        p,q=Q(p),Q(q); B=lambda t,p=p,q=q:pl_eval(bt,((ZERO,),(p,),(q,),(q,)),t)
        hit=False
        seq=(z,z+p,z+q)
        for j in range(2):
            for k in (0,4):
                b=ys[k]
                if min(seq[j],seq[j+1])<=b<=max(seq[j],seq[j+1]):
                    frac=ZERO if seq[j]==seq[j+1] else (b-seq[j])/(seq[j+1]-seq[j])
                    t=bt[j]+frac*(bt[j+1]-bt[j]);
                    assert_collision(A,B,x0,t,(GRID[k],),ZERO,'scalar_path_collision')
                    hit=True; break
            if hit: break
        if not hit:
            candidates=[k for k in (0,4) if min(ys)<=ys[k]-q<=max(ys)]
            check(bool(candidates),'scalar_terminal_crossing_exists')
            k=candidates[0]; x=inv_scalar(ys,ys[k]-q,range(4));
            assert_collision(A,B,x,HALF,(GRID[k],),ZERO,'scalar_terminal_collision')

# Exact rational planar triangulation primitives.
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def onseg(p,a,b):
    u=minus(b,a); w=minus(p,a)
    if u==(ZERO,ZERO): return ZERO if p==a else None
    if cross(u,w)!=0: return None
    j=0 if u[0] else 1
    r=w[j]/u[j]
    return r if 0<=r<=1 else None

def intersect(a,b,c,d):
    u,v,w=minus(b,a),minus(d,c),minus(c,a); den=cross(u,v)
    if den:
        s,t=cross(w,v)/den,cross(w,u)/den
        if 0<=s<=1 and 0<=t<=1: return lerp(a,b,s),s,t
        return None
    for p,s in [(a,ZERO),(b,ONE)]:
        t=onseg(p,c,d)
        if t is not None: return p,s,t
    for p,t in [(c,ZERO),(d,ONE)]:
        s=onseg(p,a,b)
        if s is not None: return p,s,t
    return None

def bary(p,T):
    a,b,c=T; u,v,w=minus(b,a),minus(c,a),minus(p,a); den=cross(u,v)
    if den:
        s,t=cross(w,v)/den,cross(u,w)/den
        return (1-s-t,s,t) if s>=0 and t>=0 and s+t<=1 else None
    for i,j in [(0,1),(1,2),(2,0)]:
        s=onseg(p,T[i],T[j])
        if s is not None:
            out=[ZERO]*3; out[i]=1-s; out[j]=s; return tuple(out)
    return None

def mix(T,w): return tuple(sum(w[i]*T[i][j] for i in range(3)) for j in range(2))
EDGES=((0,1),(1,2),(2,0))
def tri_common(T,U):
    for p in T:
        if bary(p,U) is not None: return p
    for p in U:
        if bary(p,T) is not None: return p
    for i,j in EDGES:
        for k,l in EDGES:
            hit=intersect(T[i],T[j],U[k],U[l])
            if hit: return hit[0]
    return None

def seg_tri(a,b,T):
    if bary(a,T) is not None: return a,ZERO
    if bary(b,T) is not None: return b,ONE
    for i,j in EDGES:
        hit=intersect(a,b,T[i],T[j])
        if hit:return hit[0],hit[1]
    return None

TRI=[]
for i,j in product(range(4),repeat=2):
    a=(GRID[i],GRID[j]); b=(GRID[i+1],GRID[j]); c=(GRID[i+1],GRID[j+1]); d=(GRID[i],GRID[j+1]);
    TRI.extend([(a,b,c),(a,c,d)])
BD=[(x,-ONE) for x in GRID]+[(ONE,y) for y in GRID[1:]]+[(x,ONE) for x in GRID[-2::-1]]+[(-ONE,y) for y in GRID[-2:0:-1]]
BDE=list(zip(BD,BD[1:]+BD[:1]))

def winding(z,edges):
    w=0
    for a,b in edges:
        if onseg(z,a,b) is not None:return None
        if a[1]<=z[1]<b[1] and cross(minus(b,a),minus(z,a))>0:w+=1
        elif b[1]<=z[1]<a[1] and cross(minus(b,a),minus(z,a))<0:w-=1
    return w

def pl2_encoder(vmap):
    images=[tuple(vmap[v] for v in t) for t in TRI]
    def A(x):
        for T,U in zip(TRI,images):
            p=bary(x,T)
            if p is not None:return mix(U,p)
        raise AssertionError('triangle locate')
    bounds=[(vmap[a],vmap[b]) for a,b in BDE]
    return A,images,bounds

# Near-identity but nonaffine triangulated charts, including genuine collapsed/intersecting interior cells.
for seed in range(42):
    vm={}
    for i,x in enumerate(GRID):
        for j,y in enumerate(GRID):
            dx=Q((seed*19+i*11+j*7+i*j*3)%23-11,60)
            dy=Q((seed*13+i*5+j*17+i*j*7)%23-11,60)
            vm[x,y]=(x+dx,y+dy)
    if seed%3==0: vm[ZERO,ZERO]=vm[HALF,ZERO]
    if seed%7==0:
        # Force two opposite saturated face vertices to coincide; tests the easy certificate.
        vm[-ONE,ZERO]=vm[ONE,ZERO]
    A,images,bounds=pl2_encoder(vm)
    C['planar_encoders']+=1
    found=False
    for i in range(2):
        N=[j for j,T in enumerate(TRI) if max(p[i] for p in T)<=-HALF]
        P=[j for j,T in enumerate(TRI) if min(p[i] for p in T)>=HALF]
        for j,k in product(N,P):
            z=tri_common(images[j],images[k]); C['exact_face_triangle_pairs']+=1
            if z is None:continue
            x=mix(TRI[j],bary(z,images[j])); y=mix(TRI[k],bary(z,images[k]));
            assert_collision(A,lambda t:(ZERO,ZERO),x,tnode(2,i+1),y,tnode(2,i+1),'planar_decoder_collision')
            found=True;break
        if found:break
    if found:continue
    dz=None
    for x0 in product([ZERO,Q(-1,4),Q(1,4),Q(-1,8),Q(1,8)],repeat=2):
        z=A(x0); w=winding(z,bounds)
        if w is not None and w!=0: dz=(z,x0,w);break
    check(dz is not None,'planar_degree_point')
    z,x0,w=dz;check(sup(x0)<HALF,'planar_plateau')
    for shift in range(12):
        p=(Q((shift*7+seed)%13-6,4),Q((shift*3+seed*3)%13-6,4));
        q=(Q((shift*11+seed)%17-8,5),Q((shift*5+seed*7)%17-8,5));
        if shift==0:p=q=(ZERO,ZERO)
        B=lambda t,p=p,q=q:pl_eval(bt,((ZERO,ZERO),p,q,q),t)
        seq=(z,plus(z,p),plus(z,q)); hit=False
        for i in range(2):
            for (a,b),(u,v) in zip(bounds,BDE):
                h=intersect(seq[i],seq[i+1],a,b)
                C['planar_exact_path_segment_pairs']+=1
                if h is None:continue
                _,s,r=h;t=bt[i]+s*(bt[i+1]-bt[i]);y=lerp(u,v,r)
                assert_collision(A,B,x0,t,y,ZERO,'planar_path_collision');hit=True;break
            if hit:break
        if hit:continue
        check(winding(plus(z,q),bounds)==w,'planar_degree_path_constancy')
        for j,T in enumerate(images):
            S=tuple(plus(a,q) for a in T)
            for (a,b),(u,v) in zip(bounds,BDE):
                h=seg_tri(a,b,S); C['planar_exact_terminal_pairs']+=1
                if h is None:continue
                p,r=h;y=lerp(u,v,r);x=mix(TRI[j],bary(minus(p,q),T))
                assert_collision(A,B,x,HALF,y,ZERO,'planar_terminal_collision');hit=True;break
            if hit:break
        check(hit,'planar_terminal_crossing_exists')

# Higher-dimensional triangular invertible affine encoders; no approximate arithmetic.
for d in range(1,17):
    for seed in range(27):
        mat=tuple(tuple(Q(((-1)**(i+seed))*(1+(i+seed)%4)) if i==j else Q((i*3+j*5+seed)%7-3,3) if j<i else ZERO for j in range(d)) for i in range(d))
        off=tuple(Q((i*7+seed)%19-9,3) for i in range(d))
        def L(x): return tuple(sum(mat[i][j]*x[j] for j in range(d)) for i in range(d))
        def A(x): return plus(L(x),off)
        p=tuple(Q((seed*7+i*11)%23-11,8) for i in range(d));q=tuple(Q((seed*5+i*13)%29-14,10) for i in range(d))
        if seed%3==0:p=scale(p,Q(1,4));q=scale(q,Q(1,4))
        if seed==0:p=q=(ZERO,)*d
        seq=((ZERO,)*d,p,q)
        B=lambda t: L(pl_eval(bt,(seq[0],seq[1],seq[2],seq[2]),t))
        hit=False
        for j in range(2):
            if sup(seq[j])>=1:continue
            if sup(seq[j+1])<1:continue
            ratios=[]
            for i in range(d):
                a,b=seq[j][i],seq[j+1][i]
                if abs(b)>=1:ratios.append(((ONE if b>0 else -ONE)-a)/(b-a))
            s=min(ratios);y=lerp(seq[j],seq[j+1],s);t=bt[j]+s*(bt[j+1]-bt[j]);
            check(sup(y)==1,'affine_first_boundary')
            assert_collision(A,B,(ZERO,)*d,t,y,ZERO,'affine_path_collision');hit=True;break
        if not hit:
            check(sup(p)<1 and sup(q)<1,'affine_main_path_interior')
            i=next((i for i in range(d) if q[i]),0)
            y=[ZERO]*d;y[i]=ONE if q[i]>=0 else -ONE; y=tuple(y); x=minus(y,q)
            check(sup(y)==1 and sup(x)<=1,'affine_terminal_crossing_exists')
            assert_collision(A,B,x,HALF,y,ZERO,'affine_terminal_collision')
        for i in range(d):
            # A width-(d-1) projection encoder, embedded by zero coordinates.
            A0=lambda x,i=i:tuple(ZERO if j==i else x[j] for j in range(d))
            x=[ZERO]*d;y=[ZERO]*d;x[i]=-ONE;y[i]=ONE
            assert_collision(A0,lambda t:(ZERO,)*d,tuple(x),tnode(d,i+1),tuple(y),tnode(d,i+1),'projected_width_decoder_collision')

out={'arithmetic':'fractions.Fraction, no floating point comparisons','scope':'finite exact collision controls, not the continuous degree proof','counts':dict(sorted(C.items())),'total_counted_controls':sum(C.values())}
print(json.dumps(out,sort_keys=True,indent=2))
