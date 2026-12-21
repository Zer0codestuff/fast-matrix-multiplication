"""Exact two-variable opposed-helper tape and rational shape checks."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random
import json

def add(t, A, B, C, sign, p):
    for d,v,i,a in A:
      for e,w,j,b in B:
       for l,h,k,c in C:
         key=(d+e+l,v+w+h,i,j,k); z=t[key]+sign*a*b*c
         if p:z%=p
         if z:t[key]=z
         else:t.pop(key,None)

def shift(A, de=0, dx=0):
    return [(d+de,v,i+dx,a) for d,v,i,a in A]

def one(seed,p,poles):
    rng=Random(seed); q=lambda:rng.randrange(-4,5)
    a,b,c=(2+seed%2,2+seed%3,2+(seed//3)%2)
    ax,by,cz=(2+(seed//4)%3,3+seed%2,2+(seed//2)%3)
    r=7+seed%5
    def bank(n,occasional_pole=False):
        result=[]
        for j in range(n):
            for l in range(2 if poles else 1):
                z=q()
                if p:z%=p
                if z:
                    v=((q()%4)-2) if occasional_pole and poles else l
                    result.append((0,v,j,z))
        return result
    T=[]; U=[]
    # Only A×B×C polynomial in λ. In U use true Laurent poles
    # in X and their reciprocal C gauge, preserving U regular.
    for i in range(r):
        A=bank(a); B=bank(b); C=bank(c)
        X=bank(ax); Y=bank(by); Z=bank(cz)
        if poles:
            g=1+i%3
            X=[(d,v-g,k,x) for d,v,k,x in X]
            Z=[(d,v+g,k,x) for d,v,k,x in Z]
        T.append((A,B,C));U.append((X,Y,Z))
    got=defaultdict(int);wanted=defaultdict(int); aux=defaultdict(int)
    for (A,B,C),(X,Y,Z) in zip(T,U):
        X,Y,Z=shift(X,dx=a),shift(Y,dx=b),shift(Z,dx=c)
        add(wanted,A,B,C,1,p)
        add(wanted,X,Y,Z,1,p);add(aux,X,Y,Z,1,p)
        add(got,A+shift(X,de=1),B+shift(Y,de=1),C+shift(Z,de=-2),1,p)
    # Construct literal helper factor maps. Physical Y_j in H_X
    # and X_k in H_Y are reused across all α.
    for alpha in range(cz):
      for j in range(b):
        V=[]
        for (A,B,C),(X,Y,Z) in zip(T,U):
          for ez,vz,kz,z in Z:
           if kz!=alpha: continue
           for eb,vb,kb,bv in B:
            if kb!=j: continue
            for ea,va,ka,av in A:
              V.append((ez+eb+ea,vz+vb+va,ka,z*bv*av))
            for ex,vx,kx,xv in X:
              V.append((ez+eb+ex+1,vz+vb+vx,a+kx,z*bv*xv))
        add(got,V,[(0,0,j,1)],[(-2,0,c+alpha,1)],-1,p)
      for k in range(a):
        W=[]
        for (A,B,C),(X,Y,Z) in zip(T,U):
          for ez,vz,kz,z in Z:
           if kz!=alpha: continue
           for ea,va,ka,av in A:
            if ka!=k: continue
            for ey,vy,ky,yv in Y:
              W.append((ez+ea+ey+1,vz+va+vy,b+ky,z*av*yv))
        add(got,[(0,0,k,1)],W,[(-2,0,c+alpha,1)],-1,p)
    assert not any(d<0 for d,v,i,j,k in got)
    assert all(d in (0,1,2) for d,v,i,j,k in got)
    assert {k:v for k,v in got.items() if k[0]==0}==dict(wanted)
    assert not any(v<0 for d,v,i,j,k in wanted)
    assert all(v+20*d>0 for d,v,i,j,k in got if d)
    flat=defaultdict(int)
    for (d,v,i,j,k),z in got.items():
        if not (v+20*d):flat[i,j,k]+=z
    assert dict(flat)=={(i,j,k):z for (d,v,i,j,k),z in wanted.items() if not v}
    assert aux
    return (a+ax)*(b+by)*(c+cz),len(aux),sum(d>0 for d,v,i,j,k in got),sum(v<0 for d,v,i,j,k in got)
def main():
    positions=exc=leak=poles=tapes=0
    for p,seed,with_poles in product((0,2,3,5,7),range(12),(False,True)):
      h,x,l,c=one(seed,p,with_poles)
      positions+=h;exc+=x;leak+=l;poles+=c;tapes+=1
    # Algebraic constant and uniform slack with rational witnesses.
    a0=F(2426406871192,10**13); a1=a0+F(1,10**13)
    assert (a0+4)**2 < 18 < (a1+4)**2
    assert F(186396,100000) < F(3,2)*(1+a0)
    assert F(3,2)*(1+a1) < F(186397,100000)
    shape=0
    for num in range(1,256):
        e=F(1,num+9)
        gam=2+e;delta=a0-2*e
        if delta<=0:continue
        assert gam+delta+delta*delta/(4*gam) <= F(9,4)-e
        assert F(3,4)*(gam+2*delta)==F(3,2)*(1+a0)-F(9,4)*e
        assert gam>2;shape+=1
    print(json.dumps(dict(tapes=tapes,ordered_constant_placements=positions,
      auxiliary_support_coefficients=exc,verified_higher_terms=leak,
      higher_terms_with_source_poles=poles,exact_rational_slack_checks=shape),sort_keys=True))
if __name__=="__main__":main()
