#!/usr/bin/env python3
import itertools, json, random

# Polynomial arithmetic in t over prime fields and two binary extension fields.
class Field:
    def __init__(self,q,mod=0): self.q=q; self.mod=mod
    def add(self,a,b): return a^b if self.mod else (a+b)%self.q
    def neg(self,a): return a if self.mod else (-a)%self.q
    def mul(self,a,b):
        if not self.mod: return a*b%self.q
        c=0
        while b:
            if b&1:c^=a
            b>>=1; a<<=1
            if a&self.q:a^=self.mod
        return c
    def inv(self,a):
        assert a
        if not self.mod:return pow(a,-1,self.q)
        for b in range(1,self.q):
            if self.mul(a,b)==1:return b
        raise AssertionError('not a field')

def poly(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)

def add(a,b):
    return poly(F.add(a[i] if i<len(a) else 0,b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def neg(a):return tuple(F.neg(v) for v in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    if not a or not b:return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]=F.add(c[i+j],F.mul(x,y))
    return poly(c)
def prod(a):
    v=(1,)
    for x in a:v=mul(v,x)
    return v
def summ(a):
    v=()
    for x in a:v=add(v,x)
    return v
def val(a):return next((i for i,x in enumerate(a) if x),10**9)
def shift(a,j):return (0,)*j+a if a else ()
def de_shift(a,j):
    assert val(a)>=j
    return a[j:]
def divexact(a,b):
    assert b
    a=list(a);ans=[0]*max(0,len(a)-len(b)+1);iv=F.inv(b[-1])
    while a and len(a)>=len(b):
        k=len(a)-len(b); c=F.mul(a[-1],iv);ans[k]=c
        for i,x in enumerate(b): a[k+i]=F.add(a[k+i],F.neg(F.mul(c,x)))
        while a and not a[-1]:a.pop()
    assert not a
    return poly(ans)
def lab(j):
    a=[0]
    while j:a.append(j%F.q);j//=F.q
    return poly(a)
def weight(d):
    w=0
    while d:w+=d;d//=F.q
    return w
def evalnew(d,z):return prod(sub(z,lab(j)) for j in range(d))
def newpoly(d): # monic polynomial in X, coefficients polynomials in t
    a=[(1,)]
    for j in range(d):
        b=[()]*(len(a)+1);l=neg(lab(j))
        for i,v in enumerate(a):b[i]=add(b[i],mul(v,l));b[i+1]=add(b[i+1],v)
        a=b
    return a

def xmul(a,b):
    c=[()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=add(c[i+j],mul(x,y))
    return c

def expand_new(indices):
    p=[(1,)]
    for d in indices:p=xmul(p,newpoly(d))
    coeff=[()]*len(p)
    for d in range(len(p)-1,-1,-1):
        coeff[d]=p[d]
        for j,a in enumerate(newpoly(d)):p[j]=sub(p[j],mul(coeff[d],a))
        assert not p[d]
    assert all(not x for x in coeff[:max(indices)])
    return coeff

