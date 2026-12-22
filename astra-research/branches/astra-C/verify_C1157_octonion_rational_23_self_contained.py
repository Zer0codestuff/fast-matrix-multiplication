#!/usr/bin/env python3
"""Exact 512-slot replay, no numerical library, network, or external seed."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

P=(0,1,2,4,3,6,7,5)
SIG=(1,1,1,1,1,1,-1,1)
E=tuple(tuple(int(i==j) for i in range(8)) for j in range(8))
H=(0,1,1,1,1,1,1,1)
A=((-1,-1,-1,3,-1,-1,-1,-1), (0,0,0,1,0,1,1,-1), (-1,3,-1,-1,-1,-1,-1,-1))
F=((1,-1,1,1,-1,-1,-1,1), (-1,1,-1,-1,-1,1,1,-1), (1,1,-3,-3,1,1,1,-3))
D=(2,4,1)

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def sc(k,a):
    return tuple(k*x for x in a)
def cb(a):
    return (a[0],)+tuple(-x for x in a[1:])
def qm(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,
        a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def om(x,y):
    a,b=x[:4],x[4:]; c,d=y[:4],y[4:]
    return add(qm(a,c),sc(-1,qm(cb(d),b)))+add(qm(d,a),qm(b,cb(c)))
def shift(x,d):
    return (x[0],)+tuple(x[(i-1-d)%7+1] for i in range(1,8))
def old_basis(i): return sc(SIG[i],E[P[i]])
def target(i,j,k): return SIG[k]*om(old_basis(i),old_basis(j))[P[k]]
def outer(rows,i,j,k):
    return rows[0][i]*rows[1][j]*rows[2][k]
def shifted(rows,g):
    return tuple(shift(a,g) for a in rows)
def no_scaled_sum(rows,i,j,k):
    return sum(outer(shifted(rows,g),i,j,k) for g in range(7))
def fixed_exact():
    e=E[0]
    return [
        (1,(add(e,H),add(e,sc(-1,H)),add(sc(5,e),H))),
        (2,(add(sc(3,e),sc(-1,H)),e,add(sc(3,e),sc(-1,H)))),
    ]
def perturb(t):
    v=tuple(shift(a,d) for a,d in zip(A,D))
    x=tuple(add(a,sc(t,b)) for a,b in zip(A,v))
    y=tuple(add(a,sc(-t,b)) for a,b in zip(A,v))
    out=[(1/(2*t),shifted(x,g)) for g in range(7)]
    out.extend((-1/(2*t),shifted(y,g)) for g in range(7))
    out.extend((1,shifted(F,g)) for g in range(7))
    out.extend(fixed_exact())
    return out


def main():
    v=tuple(shift(a,d) for a,d in zip(A,D))
    trange=(Fraction(1,2),Fraction(-2,3))
    tapes=[perturb(t) for t in trange]
    for tape in tapes: assert len(tape)==23
    for i,j,k in product(range(8),repeat=3):
        val=no_scaled_sum(F,i,j,k)+sum(w*outer(r,i,j,k) for w,r in fixed_exact())
        for s in range(3):
            mixed=tuple(v[r] if r==s else A[r] for r in range(3))
            val+=no_scaled_sum(mixed,i,j,k)
        assert val==16*target(i,j,k), (i,j,k,val,16*target(i,j,k))
        for t,tape in zip(trange,tapes):
            got=sum(w*outer(r,i,j,k) for w,r in tape)
            assert got==val+t*t*no_scaled_sum(v,i,j,k)
    out={"basis_original_indices":P,"basis_signs":SIG,"orbit_A_integer":A,"cyclic_displacement":D,
         "finite_orbit_integer":F,"fixed_integer_weighted_rows":fixed_exact(),
         "global_factor":16,"terms_at_t_nonzero":23,"exact_constant_entries":512,
         "central_tape_parameter_replay":[str(t) for t in trange],"exact_parameter_entries":1024}
    Path("C-FMM-1157-SELF-CONTAINED-23-CERT.json").write_text(json.dumps(out,indent=2)+"\n")
    print("Cayley-Dickson matched all 512 integer constant coefficients and 1024 exact parameter coefficients; 23 terms.")
if __name__=="__main__":
    main()
