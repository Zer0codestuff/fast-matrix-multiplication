#!/usr/bin/env python3
"""Exact coefficient controls for the proof; no solver or external packages."""
import json
from itertools import product

LATIN = ((1,0,0,0,5,4), (0,1,0,5,0,3), (0,0,1,6,3,0),
         (3,4,0,2,0,0), (6,0,4,0,2,0), (0,6,5,0,0,2))
def capacity(*shape):
    return min((b*h*(h+1)+c*(a-h)*(a+1-h))//(a+1)
               for a,b,c in ((shape[0],shape[1],shape[2]),
                             (shape[1],shape[2],shape[0]),
                             (shape[2],shape[0],shape[1]))
               for h in range(a+1))
def tr(x,y,z):
    return int(x is not None and y is not None and z is not None
               and x[1]==y[0] and y[1]==z[0] and z[1]==x[0])

def lower():
    labels=[(a,b,s-1) for a,row in enumerate(LATIN)
            for b,s in enumerate(row) if s]
    assert len(labels)==18
    for i,j,k in product(range(18),repeat=3):
        a,b,_=labels[i]
        _,bb,c=labels[j]
        aa,_,cc=labels[k]
        assert tr((a,b),(bb,c),(cc,aa))==int(i==j==k)
    return len(labels)**3

def cyclic():
    checked=nonzero=killed=0
    # For each axis, independently make t(l) zero or one.
    for bit in product((0,1),repeat=3):
        t=[1-x for x in bit]
        legs=[[(0,i,0,i) for i in range(5)]+[(1,i,i,t[(j+1)%3]) for i in range(5)]
              for j in range(3)]
        for mats in product(*legs):
            used=[(ij[2],ij[3]) for ij in mats]
            c=tr(*used)
            checked+=1
            nonzero+=c
            # Test on the kernels of r_j(l_(j+1)) and t_j(u_j).
            live=[s!=0 if tag==0 else s!=t[j]
                  for j,(tag,s,_,_) in enumerate(mats)]
            if all(live):
                assert c==0
                killed+=1
    return dict(all_coefficients=checked,nonzero_coefficients=nonzero,
                on_six_function_common_kernels=killed)

def mixed_orthogonal():
    # A-line e0, B-line e0, B-covector e5*, T_C=C[2:], C1=C[:2].
    X=[(a,b) for a,b in product(range(6),range(1,6))]
    Y=[(b,c) for b,c in product(range(5),range(6)) if c<2 or b==0]
    Z=[(c,a) for c,a in product(range(6),range(1,6))]
    n=nonzero=0
    for x,y,z in product(X,Y,Z):
        xc=(x[0]-1,x[1]-1) if x[0]>0 and 1<=x[1]<5 else None
        yc=(y[0]-1,y[1]) if 1<=y[0]<5 and y[1]<2 else None
        zc=(z[0],z[1]-1) if z[0]<2 else None
        v=tr(x,y,z)
        assert v==tr(xc,yc,zc)
        n+=1
        nonzero+=v
    return dict(coefficients=n,nonzero=nonzero)

def mixed_nonorthogonal():
    # In the quotients A'=B'=K^5, take u=e2, psi=e4*.
    # C1=C[:2] and T_C=C[2:].
    X=list(product(range(5),repeat=2))
    Y=[(b,c) for b,c in product(range(5),range(6)) if c<2 or b==2]
    Z=[(c,a) for c,a in product(range(6),range(5)) if c<2 or a==4]
    n=nonzero=extra=0
    for x,y,z in product(X,Y,Z):
        first=tr(x,y,z) if y[1]<2 and z[0]<2 else 0
        second=int(x==(4,2) and y[1]>=2 and y[1]==z[0])
        v=tr(x,y,z)
        assert v==first+second
        n+=1
        nonzero+=v
        extra+=second
    return dict(coefficients=n,nonzero=nonzero,one_fixed_X_coefficient=extra)

def main():
    rectangles=[capacity(d,6,5) for d in range(1,7)]
    thin=[capacity(2,6,4),capacity(5,4,2),capacity(5,5,2)]
    assert rectangles==[5,7,10,13,16,18] and thin==[6,6,6]
    choices=set(product((0,1),repeat=3))
    uniform={(0,0,0),(1,1,1)}
    mixed={(1,0,0),(0,1,0),(0,0,1),(0,1,1),(1,0,1),(1,1,0)}
    assert choices==uniform|mixed
    print(json.dumps(dict(lower_ordered_coefficients=lower(),
        rectangle_inputs=rectangles,thin_inputs=thin,
        uniform_orientation_choices=len(uniform),mixed_orientation_choices=len(mixed),
        cyclic_residual=cyclic(),mixed_orthogonal=mixed_orthogonal(),
        mixed_nonorthogonal=mixed_nonorthogonal()),sort_keys=True,indent=2))

if __name__=='__main__':
    main()
