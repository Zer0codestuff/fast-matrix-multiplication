#!/usr/bin/env python3
"""Finite exact arithmetic controls for the mathematical binary score game."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import json

ZERO, ONE, HALF = Q(0), Q(1), Q(1,2)
counts = {}

def ck(key, ok):
    assert ok, key
    counts[key] = counts.get(key, 0) + 1

def quad(w=ONE):
    return ('q',w,ZERO,ZERO)

def hinge(a,w=ONE,tie=HALF):
    return ('h',w,a,tie)

def smooth(a,d,w=ONE):
    assert 0<d<min(a,1-a)
    return ('s',w,a,d)

def fg(items,p):
    val, g = ZERO, ZERO
    for kind,w,a,d in items:
        if kind == 'q':
            v,h=p*p/2,p
        elif kind == 'h':
            v=max(ZERO,p-a)
            h=ONE if p>a else ZERO if p<a else d
        elif p<=a-d:
            v,h=ZERO,ZERO
        elif p>=a+d:
            v,h=p-a,ONE
        else:
            z=p-a+d
            v,h=z*z/(4*d),z/(2*d)
        val+=w*v
        g+=w*h
    return val,g

def normfg(items,p):
    v,g=fg(items,p)
    z,h=fg(items,HALF)
    return v-z-h*(p-HALF),g-h

def mass(items,l,r):
    m=ZERO
    for kind,w,a,d in items:
        if kind=='q':
            m+=w*(r-l)
        elif kind=='h':
            if l<=a<=r: m+=w
        else:
            m+=w*max(ZERO,min(r,a+d)-max(l,a-d))/(2*d)
    return m

def loss(items,p,y,normal=False):
    f,g=(normfg if normal else fg)(items,p)
    return -f+(p-y)*g

def probs(T,x):
    return [comb(T,k)*x**k*(1-x)**(T-k) for k in range(T+1)]

def kernel(T,x,a,ps=None):
    if ps is None: ps=probs(T,x)
    return sum((pr*max(ZERO,Q(k,T)-a) for k,pr in enumerate(ps)),ZERO)-max(ZERO,x-a)

def gap(T,x,vals,items,ps=None):
    if ps is None: ps=probs(T,x)
    return T*(sum((pr*v for pr,v in zip(ps,vals)),ZERO)-fg(items,x)[0])

def pieces(l,r,sigma2):
    # At most 1+24*(r-l)/sigma, length <=sigma/24, by exact squares.
    n=1
    while n*n*sigma2<24**2*(r-l)**2: n+=1
    return [(l+(r-l)*Q(i,n),l+(r-l)*Q(i+1,n)) for i in range(n)]

def center(piece):
    return (piece[0]+piece[1])/2

# Binomial kernel, moment comparison and boundary estimates.
for T in range(2,25):
    xs={Q(j,T+2) for j in range(1,T+2)}
    xs|={Q(j,9) for j in range(1,9) if Q(1,T+2)<=Q(j,9)<=1-Q(1,T+2)}
    for x in sorted(xs):
        ps=probs(T,x); sig2=x*(1-x)/T
        ck('binomial_probability',sum(ps)==1)
        ck('binomial_mean',sum((Q(k,T)*p for k,p in enumerate(ps)))==x)
        m2=sum(((Q(k,T)-x)**2*p for k,p in enumerate(ps)))
        m4=sum(((Q(k,T)-x)**4*p for k,p in enumerate(ps)))
        ma=sum((abs(Q(k,T)-x)*p for k,p in enumerate(ps)))
        ck('variance',m2==sig2)
        ck('fourth_moment',m4==3*sig2**2+sig2*(1-6*x*(1-x))/T**2)
        ck('fourth_upper',m4<=6*sig2**2)
        ck('absolute_moment',9*ma**2>=sig2)
        ck('mean_kernel',kernel(T,x,x,ps)==ma/2)
        cand={Q(j,2*T+1) for j in range(2*T+2)}
        cand.update(a for a in [x, x-Q(1,10*T),x+Q(1,10*T)] if 0<=a<=1)
        for a in sorted(cand):
            ka=kernel(T,x,a,ps)
            ck('jensen_kernel',ka>=0)
            ck('kernel_lipschitz_from_center',ka>=ma/2-abs(x-a))
            if 144*(a-x)**2<=sig2:
                ck('central_kernel_floor',144*ka**2>=sig2)
    x=1-Q(1,T)
    ps=probs(T,x)
    ck('boundary_probability',ps[-1]>=Q(1,4))
    for j in range(9):
        a=x+Q(j,8*T)
        ck('boundary_weight',kernel(T,x,a,ps)>=Q(1,4)*(1-a))
        ck('boundary_weight',kernel(T,1-x,1-a)>=Q(1,4)*(1-a))

# Literal empirical-count paths and curvature interval covering.
for T in range(1,10):
    potentials=[
        (quad(),),
        (hinge(HALF,ONE,ZERO),),
        (hinge(HALF,ONE,ONE),),
        (smooth(Q(2,5),Q(1,30)),),
        (quad(Q(1,3)),hinge(Q(1,T+3),Q(5,3),Q(1,3)),
         hinge(Q(T+2,T+3),Q(2,3)),smooth(Q(4,7),Q(1,40),Q(5,7))),
        (smooth(Q(1,4),Q(1,50),Q(1,6)),smooth(Q(3,4),Q(1,80),Q(7,5)),
         hinge(Q(2,3),Q(8,3),ZERO)),
    ]
    edges={}
    points={HALF}
    shells=[]
    if T>=2:
        u=Q(1,T)
        while u<=HALF:
            sh=pieces(1-min(2*u,HALF),1-u,u/T)
            shells.append(sh)
            for pair in sh:
                points.add(center(pair)); points.add(1-center(pair))
            u*=2
        points|={Q(1,T),1-Q(1,T)}
    for t in range(T):
        for k in range(t+1):
            p=Q(k+1,t+2)
            for y in [0,1]:
                nxt=Q(k+1+y,t+3)
                l,r=sorted([p,nxt])
                sig2=p*(1-p)/T
                ps=pieces(l,r,sig2)
                edges[t,k,y]=p,nxt,l,r,sig2,ps
                for pair in ps:
                    x=center(pair)
                    ck('relative_variance',x*(1-x)>=p*(1-p)/2)
                    ck('piece_small',144*max((x-pair[0])**2,(x-pair[1])**2)<=x*(1-x)/T)
                    points.add(x)
    point_probs={x:probs(T,x) for x in sorted(points)}
    for items in potentials:
        vals=[fg(items,Q(k,T))[0] for k in range(T+1)]
        L=max(gap(T,x,vals,items,point_probs[x]) for x in points)
        ck('gap_positive',L>0)
        # All interpolation centers needed by the literal step proof are included.
        for key,(p,nxt,l,r,sig2,ps) in edges.items():
            w=r-l
            mlive=mass(items,l,r)
            mcover=sum((mass(items,*piece) for piece in ps),ZERO)
            ck('closed_atom_cover',mlive<=mcover)
            for piece in ps:
                x=center(piece)
                m=mass(items,*piece)
                ck('mass_local_kernel_bound',m*m*T*T*(x*(1-x)/T)<=144*L*L)
            if T>=2:
                rest=max(ZERO,mlive-576*L*w/(T*sig2))
                ck('mass_transport_bound',rest**2*T*T*sig2<=24**2*L**2)
            f,g=normfg(items,p); fn,gn=normfg(items,nxt)
            D=fn-f-g*(nxt-p)
            ck('bregman_closed_atom',0<=D<=w*mlive)
            t,k,y=key
            ck('count_telescope',(t+3)*fn-(t+2)*f==-loss(items,p,y,True)+(t+3)*D)
            ck('harmonic_pointwise',(Q(y)-p)**2/((t+3)*p*(1-p))<=
                (ONE/(k+1) if y else ONE/(t-k+1)))
        if T>=2:
            for sh in shells:
                ck('dyadic_shell_mass',sum((mass(items,*ab) for ab in sh),ZERO)<=600*L)
                ck('dyadic_shell_mass',sum((mass(items,1-ab[1],1-ab[0]) for ab in sh),ZERO)<=600*L)
        for ys in product([0,1],repeat=T):
            k=0; total=ZERO; rem=ZERO; harmonic=ZERO
            for t,y in enumerate(ys):
                p,nxt,*_=edges[t,k,y]
                f,g=normfg(items,p); fn,_=normfg(items,nxt)
                D=fn-f-g*(nxt-p)
                total+=loss(items,p,y,True); rem+=(t+3)*D
                harmonic+=(y-p)**2/((t+3)*p*(1-p))
                k+=y
            q=Q(k,T); pT=Q(k+1,T+2)
            endpoint=T*normfg(items,q)[0]-(T+2)*normfg(items,pT)[0]
            R=total+T*normfg(items,q)[0]
            ck('actual_word_telescope',R==endpoint+rem)
            H=sum((ONE/i for i in range(1,k+1)),ZERO)+sum((ONE/i for i in range(1,T-k+1)),ZERO)
            ck('full_harmonic',harmonic<=H)
            if T>=2:
                ck('endpoint_shell_bound',endpoint<=L*(4+600*len(shells)))
            else:
                ck('one_round',R<=2*L)
            ck('finite_relative_upper',max(ZERO,R)**2<=10000**2*T*L*L)

# One fixed collection of smoothed hinges avoiding complete finite report trees.
def forecast(tag,T,h):
    t=len(h); k=sum(h)
    if tag==0: return Q(k+1,t+2)
    if tag==1: return Q((k*17+t*11+T*5)%21,20)
    if tag==2: return Q((int('1'+''.join(map(str,h)),2)+3*T)%17,16)
    return Q(1,2)

for tag in range(4):
    cuts=[2,4,7,10]
    bands=[]
    for j,(A,B) in enumerate(zip(cuts,cuts[1:]),1):
        ps={forecast(tag,T,h) for T in range(A,B) for t in range(T)
            for h in product([0,1],repeat=t)}
        lo=HALF+Q(1,2**(j+3)); hi=HALF+Q(1,2**(j+2))
        n=2
        while True:
            cand=[lo+(hi-lo)*Q(i,n) for i in range(1,n)]
            a=next((x for x in cand if x not in ps),None)
            if a is not None: break
            n*=2
        d=min(a-lo,hi-a,min(abs(a-x) for x in ps))/3
        ck('band_transition_nonzero',d>0)
        for x in ps:
            ck('band_tree_avoidance',abs(a-x)>d)
            f,g=fg((smooth(a,d),),x)
            ck('band_exact_exterior',f==max(ZERO,x-a) and g==int(x>a))
        bands.append((A,B,a,d,Q(1,2**j)))
    comps=[(quad(),)]+[(smooth(a,d,w),) for _,_,a,d,w in bands]
    allitems=tuple(item for comp in comps for item in comp)
    for j,(A,B,a,d,w) in enumerate(bands):
        for T in range(A,B):
            h=[]; reports=[]
            for _ in range(T):
                p=forecast(tag,T,tuple(h)); reports.append(p)
                h.append(int(p<a))
            q=Q(sum(h),T)
            rs=[]
            for comp in comps:
                for p,y in zip(reports,h):
                    ck('round_antithreshold_monotone',loss(comp,p,y)>=loss(comp,a,y))
                R=sum((loss(comp,p,y) for p,y in zip(reports,h)),ZERO)+T*fg(comp,q)[0]
                ck('component_regret_nonnegative',R>=0)
                rs.append(R)
            R=sum((loss(allitems,p,y) for p,y in zip(reports,h)),ZERO)+T*fg(allitems,q)[0]
            ck('score_linear_regret',R==sum(rs))
            ck('target_linear_regret',rs[j+1]>=Q(2,9)*w*T)
            ck('fixed_score_linear_regret',R>=Q(2,9)*w*T)
    # Exact slope-dual inequality for the continuously differentiated fixture.
    grid=[Q(k,40) for k in range(41)]+[a-d for _,_,a,d,_ in bands]+[a+d for _,_,a,d,_ in bands]
    for p in grid:
        for q in grid:
            gp=fg(allitems,p)[1]; gq=fg(allitems,q)[1]
            for y in [0,1]:
                ck('known_score_dual_linear_bound',loss(allitems,p,y)-loss(allitems,q,y)<=
                    (p-y)*(gp-gq))

print(json.dumps({'arithmetic':'exact fractions, finite deterministic trees and binomial sums',
                  'checks':dict(sorted(counts.items())),'total':sum(counts.values())},
                 indent=2,sort_keys=True))
