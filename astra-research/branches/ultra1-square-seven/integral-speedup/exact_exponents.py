#!/usr/bin/env python3
"""Integer interval audit of the ordinary-square exponent for the slice method."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
import math,json
from pathlib import Path
from functools import lru_cache

H=Path(__file__).resolve().parent

def probe(d,r,n,s,power,regen):
    d,r,n,s=[x**power for x in (d,r,n,s)]
    t=r+s-2*n
    if t<=s:return 3.
    u=(r+s)**regen-2*((n+t)**regen-t**regen)
    def g(q,theta):
        b=r+s**theta
        return ((d**q+t**theta)/b)**regen-1+math.exp(theta*math.log(u)-regen*math.log(b))-(t**theta/b)**regen
    lo,hi=2.,3.
    for _ in range(46):
        m=(lo+hi)/2
        if min(g(m,m/3+(1-m/3)*i/80)for i in range(81))>0:hi=m
        else:lo=m
    return hi

# Rigorous log bounds with fixed-point integer arithmetic and exact
# atanh-series remainders. Decimal only proposes the endpoints.
S=10**14
U=10**72
@lru_cache(maxsize=None)
def a_log(a,b):
    assert b<=a<=2*b
    if a==b:return 0,0
    z=a-b;d=a+b
    zl=U*z//d;zh=(U*z+d-1)//d
    l=zl;h=zh;ll=hl=0
    z2l=l*l//U;z2h=(h*h+U-1)//U
    N=81
    for j in range(N):
        f=2*j+1
        ll+=2*l//f
        hl+=(2*h+f-1)//f
        l=l*z2l//U
        h=(h*z2h+U-1)//U
    # z<=1/3, and denominator (2*N+1)(1-z^2) >=1.
    hl+=2*h
    return ll,hl

@lru_cache(maxsize=None)
def log_bounds(n):
    k=n.bit_length()-1
    l,h=a_log(n,1<<k);x,y=a_log(2,1)
    return l+k*x,h+k*y

@lru_cache(maxsize=None)
def power_bounds(base,q):
    a,b=q.numerator,q.denominator
    if a==0 or base==1:return S,S
    if b==1:
        z=base**a*S;return z,z
    with localcontext() as c:
        c.prec=110
        k=int((D(base)**(D(a)/D(b)))*D(S))
    lo,hi=k-1,k+2
    bl,bh=log_bounds(base);sl,sh=log_bounds(S)
    xl,xh=log_bounds(lo);yl,yh=log_bounds(hi)
    assert (xh-sl)*b<=bl*a
    assert (yl-sh)*b>bh*a
    return lo,hi

def certify(label,d,r,n,s,p,rgen,q):
    r0=r;d,r,n,s=[x**p for x in (d,r,n,s)]
    t=r+s-2*n;u=(r+s)**rgen-2*((n+t)**rgen-t**rgen)
    assert t>s and u>=t**rgen
    dl,dh=power_bounds(d,q)
    def gap(a,b):
        tl,th=power_bounds(t,a)
        sl,sh=power_bounds(s,b)
        ul,uh=power_bounds(u,a)
        tl2,th2=power_bounds(t**rgen,b)
        return (dl+tl)**rgen-(r*S+sh)**rgen+(ul-th2)*S**(rgen-1)
    Q=[(q/3,F(1))];N=0;depth=0
    while Q:
        a,b=Q.pop()
        if gap(a,b)>0:N+=1;continue
        if b-a<F(1,1048576):return None
        m=(a+b)/2
        Q.extend(((a,m),(m,b)))
    return dict(label=label,ordinary_side=d,original_r_power=r,base_repetitions=p,regenerated_power=rgen,base_original_r=r0,paid_width=s,first_recovered_width=t,recovered_width=u,certified_q=str(q),comparison_interval_count=N)

def main():
    src=[('Strassen',2,7,4,4),('Smirnov3 generic integral',3,20,9,9),('Smirnov3 unit low slice',3,20,9,6),('Smirnov4 generic integral',4,46,16,16),('rectangular pair six-square',6,140,36,36),('Smirnov5 generic integral',5,90,25,25)]
    # A paid width is only added once all required cyclic orientations are certified.
    for file in sorted(H.glob('simultaneous-*-audit.json')):
        R=json.loads(file.read_text())
        if not any(a['found']for a in R):continue
        head=next(a for a in R if a['found']);k=head['selected'];label=head['label']
        if label not in ('strassen','3','4','5','6'):continue
        d=2 if label=='strassen' else int(label);r={2:7,3:20,4:46,5:90,6:140}[d]
        if (d,d*d-k) in ((3,6),):continue
        src.append((f'{d} square unit {k}-drop',d,r,d*d,d*d-k))
    zx=[list(H.glob('simultaneous-'+label+'-2-*.json')) for label in ('233','322')]
    if all(any(not r.name.endswith('audit.json')for r in p)for p in zx):src.append(('paired 233 and 322 unit low slices',6,140,36,16))
    for file in sorted(H.glob('hierarchical-3-*-audit.json')):
        R=json.loads(file.read_text())
        if len(R)==3 and all(a['found']for a in R):src.append(('Smirnov3 two-layer four-drop',3,20,9,5))
    W0=[]
    Z={1:(1,1)}
    for _,d,r,n,s in src:
        best=Z.get(d)
        if best is None or r<best[0] or (r==best[0] and s<best[1]):Z[d]=(r,s)
    for d,r,n,s in [(6,140,36,12),(8,7*46,64,2*12),(12,20*46,144,6*12),(18,2744,324,4*6*6)]:
        if d==8 and Z.get(4)!= (46,12):continue
        if d==12 and Z.get(4)!= (46,12):continue
        if d==6 and Z.get(2)!= (7,2):continue
        W0.append((f'{d} square heterogeneous rank and slice',d,r,n,s))
    src.extend(W0)
    A=[]
    for label,d,r,n,s in src:
        k0,p,g=min((probe(d,r,n,s,p,g),p,g)for p in range(1,7)for g in range(1,8)if (r**p+s**p-2*n**p)>s**p)
        c=None
        for add in (1,2,4,10,20):
            q=F(math.floor(k0*1000)+add,1000);c=certify(label,d,r,n,s,p,g,q)
            if c is not None:break
        assert c
        print({**c,'float_scout':k0},flush=True);A.append(c)
        (H/'spectral-interval-audit.json').write_text(json.dumps(A,separators=(',',':'))+'\n')

if __name__=='__main__':main()
