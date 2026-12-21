#!/usr/bin/env python3
"""Exact regression fixtures for the local selector and paired quota calculation."""
from collections import Counter
from fractions import Fraction as Q
import json


def left(y,B):
    return ((y+B//2)//B)*B-B//2

def good(y,l,B):
    r=y-left(y,B)
    return min(r,B-r)>=l

def zadd(v,*terms):
    for k,w in terms:
        v[k]+=w
        if not v[k]:
            del v[k]

def test_selector():
    count=Counter()
    for a,l,cut in [(11,7,3),(2**93+11,17,6),(-31,30,23),(4,8,4),(2**40,33,8)]:
        D=2**(l.bit_length()-1)
        F=16; B=F*D
        beta=Q(2*cut-1,D)
        for N in (1,B//4,B//4+11,2*B+9):
            assert sum(not good(y,l,B) for y in range(N)) <= Q(32*N,F)
            if N<=B//4: assert all(good(y,l,B) for y in range(N))
            yy={0,N-1}
            for j in range(-1,3):
                for de in range(-l-1,l+2):
                    y=B//2+j*B+de
                    if 0<=y<N: yy.add(y)
            for x in range(a,a+l):
                X=Q(x-a,D); v=int(x>=a+cut)
                for u in range(a,a+l):
                    U=Q(u-a,D)
                    for y in yy:
                        yp=x+y-u
                        if not (0<=yp<N and good(y,l,B) and good(yp,l,B)): continue
                        w,wp=left(y,B),left(yp,B)
                        assert w==wp
                        Y,Z=Q(y-w,D),Q(yp-wp+u-a,D)
                        assert X+Y==Z
                        for j in (0,1):
                            pieces=(v*(2*X-beta),2*j*Y,j*(beta-2*Z))
                            exact=sum(pieces)
                            assert exact==(j-v)*Q(2*(a+cut)-1-2*x,D)
                            assert (exact>0)==(j!=v)
                            assert all(abs(p)<=3*F+8 for p in pieces)
                            assert all((p*D).denominator==1 for p in pieces)
                            count['branch_coefficients']+=1
                        pieces=(X*X,U*U+2*U*Y,-2*U*Z)
                        assert sum(pieces)==(X-U)**2
                        assert all(abs(p)<=6*F+8 for p in pieces)
                        assert all((p*D*D).denominator==1 for p in pieces)
                        count['final_coefficients']+=1
    return count


def fencode(m,s,p,h):
    if m<p: yield m,s,1
    if m>0: yield m-1,s+h,-1

def decode(j,w,p,h,o):
    if w<o:
        for m in range(j+1):
            yield ('f',m,w-m*h),1
    elif w<p*h:
        for m in range(j+1,w//h+1):
            yield ('f',m,w-m*h),-1
        yield ('q',w-o),1
    else:
        for m in range(j+1,p+1):
            yield ('f',m,w-m*h),-1

def test_two_block():
    count=Counter()
    for a in range(1,6):
      for b in range(1,6):
        for c in range(1,6):
          for h in range(1,7):
            if (a+b+c-1)%h: continue
            p=(a+b+c-1)//h
            o=a+b-1
            for ell in range(a):
              for m in range(p+1):
                for s in range(b):
                    acc=Counter()
                    for j,e,k in fencode(m,s,p,h):
                        zadd(acc,*((d,k*v) for d,v in decode(j,j*h+e+ell,p,h,o)))
                    assert acc=={('f',m,s+ell):1},(a,b,c,p,h,ell,m,s,acc)
                    count['ordinary_pair_coefficients']+=1
              for s in range(b,p*h):
                  j,e=divmod(s,h)
                  dec=dict(decode(j,s+ell,p,h,o))
                  expect={('q',s+ell-o):1} if o<=s+ell<p*h else {}
                  assert {d:v for d,v in dec.items() if d[0]=='q'}==expect
                  count['exchange_pair_coefficients']+=1
                  count['mixed_nonzero']+=int(any(d[0]=='f' for d in dec))
            count['split_charts']+=1
    assert count['mixed_nonzero']
    return count


DEG=5

def const(a):
    return [Q(a)]+[Q(0)]*DEG

def add(a,b):
    return [x+y for x,y in zip(a,b)]

def scale(a,c):
    return [x*c for x in a]

def mul(a,b):
    return [sum(a[k]*b[d-k] for k in range(d+1)) for d in range(DEG+1)]

def inv(a):
    out=[1/a[0]]
    for d in range(1,DEG+1):
        out.append(-sum(a[j]*out[d-j] for j in range(1,d+1))/a[0])
    return out

def compose(poly,x):
    a=const(0)
    for c in reversed(poly):
        a=add(const(c),mul(x,a))
    return a

def test_quota():
    one,t=const(1),[Q(0),Q(1)]+[Q(0)]*(DEG-1)
    tt=mul(t,inv(add(one,scale(t,-1))))
    S=[Q(0)]+[Q(1,j) for j in range(1,DEG+1)]
    SS=compose(S,tt)
    out={}
    for eps in (Q(0),Q(1,1000),Q(1,100),Q(1,10),Q(1,7)):
        B=scale(t,Q(1,2)+eps)
        A=mul(scale(t,Q(1,2)-eps),inv(add(one,scale(B,-1))))
        AA=compose(A,tt)
        assert mul(add(one,scale(A,-1)),add(one,scale(B,-1)))==add(one,scale(t,-1))
        val=add(scale(mul(add(one,scale(A,-1)),S),Q(1,2)+eps),
                mul(mul(B,add(one,scale(AA,-1))),SS))
        drift=add(add(val,scale(add(S,SS),Q(-1,4))),scale(S,-eps))
        assert drift[:3]==[0,0,eps+eps*eps], (eps,drift)
        out[str(eps)]=[str(x) for x in drift]
    # Independent two-step Markov replay with full cut coins, including
    # both choices when the controller first sees X. Pay gains in each pair.
    n=0
    for eps in (Q(0),Q(1,99),Q(1,11)):
      for t0 in map(Q,('1/8','1/12','1/29')):
        t1=t0/(1-t0)
        probs=lambda t:(Q(1,2)-eps)*t/(1-(Q(1,2)+eps)*t)
        p0=Q(1,2)+eps
        means=[Q(0),Q(0)]
        marginal=Counter()
        for initial in range(3):
          for a0 in range(2):
            st=initial*(1-a0)
            opts=[(3-st,Q(1))] if st else [(1,Q(1,2)),(2,Q(1,2))]
            for I,coin in opts:
              for b0 in range(2):
                nxt=I if b0 else st
                for a1 in range(2):
                  st2=nxt*(1-a1)
                  for b1 in range(2):
                    final=(3-I) if b1 else st2
                    p=(1-p0 if not initial else p0/2)*coin
                    for bit,q in zip((a0,b0,a1,b1),
                         (probs(t0),p0*t0,probs(t1),p0*t1)):
                        p*=q if bit else 1-q
                    marginal[final]+=p
                    means[0]+=p*int(bool(st) and st!=I)
                    means[1]+=p*int(bool(st2) and st2!=3-I)
                    n+=1
        assert sum(marginal.values())==1
        assert marginal[1]+marginal[2]==p0
        assert marginal[1]==marginal[2]
        assert means==[p0*(1-probs(t0)),p0*t0*(1-probs(t1))]
    return {'exact_drift_coefficients_in_natural_log_units':out,'two_pair_trajectories':n}


def test_prime_charts():
    # Exact quotient rings Z[t]/Phi_{p^h}; each nonzero Vandermonde
    # difference divides p and the full root sum vanishes away from period.
    cases=0
    for p in (2,3):
      for h in (1,2,3):
        L=p**h; j=L//p; n=L-j
        def ring(d):
            a=list(d)
            while len(a)>n:
                k=len(a)-1; c=a.pop()
                for e in range(0,n,j): a[k-n+e]-=c
            a.extend([0]*(n-len(a)))
            return a
        def plus(a,b,c=1):
            return [v+c*w for v,w in zip(a,b)]
        def times(a,b):
            out=[0]*(2*n-1)
            for i,u in enumerate(a):
                for k,v in enumerate(b): out[i+k]+=u*v
            return ring(out)
        roots=[ring([0]*i+[1]) for i in range(L)]
        one=roots[0]; zero=ring([])
        for a in range(1,L):
            q=L
            while a%(L//q*p)==0: q//=p
            step=q//p
            D=plus(one,roots[a],-1)
            A=zero
            for u in range(0,q,step):
                for k in range(u): A=plus(A,roots[(a*k)%L])
            assert times(D,A)==[p*v for v in one]
            assert sumroot(roots,[a*k%L for k in range(L)],zero,plus)==zero
            cases+=1
        assert times(roots[-1],roots[1])==one
    assert 3-2==1
    return cases

def sumroot(roots,is_,zero,plus):
    for i in is_: zero=plus(zero,roots[i])
    return zero


if __name__=='__main__':
    print(json.dumps({'localized_guard':test_selector(),'integer_two_block':test_two_block(),
                      'paired_quota':test_quota(),'prime_power_chart_checks':test_prime_charts()},
                     indent=2,sort_keys=True))
