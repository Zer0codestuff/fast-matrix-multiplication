#!/usr/bin/env python3
"""Outward rational pressure certificate for within-word tame P4 rebalancing."""
from fractions import Fraction as Q
import hashlib,json
from pathlib import Path
import certify_spectral_four as four
import certify_type_spectral as core
from certify_type_spectral import add,mul,logi,I,pow_bounds
P=Path(__file__)
parent=four.funcs

def balance(e):
    t=e/3; b=e-2; a=(e-1)/2
    # Equality of the two geometric rows chooses the constant only.
    # The branch decisions below do not require the exact root.
    l,h=Q(0),Q(1)
    def prices(u):
        E=mul(I(2),pow_bounds(2,I(u*t+1-u)))
        C=add(I(2),pow_bounds(2,I(u*t+(1-u)*b)))
        return E,C
    for _ in range(32):
        u=(l+h)/2;E,C=prices(u)
        if E[0]>C[1]:l=u
        elif C[0]>E[1]:h=u
        else:break
    u=(l+h)/2;E,C=prices(u)
    return u,max(E[1],C[1]),logi(add(I(2),pow_bounds(2,I(a))))[1]

def funcs(e):
    A,s=parent(e)
    u,G,L=balance(e)
    z=core.logr(G)[1]
    A[0].append((z,z,L,L))
    return A,[s,hashlib.sha256(P.read_bytes()).hexdigest()]

if __name__=='__main__':
    import sys
    core.funcs=funcs
    menu=[(30,11874,209,'2.7550734'),(30,11877,210,'2.7551330'),(32,14183,240,'2.7551709')]
    if len(sys.argv)>1:menu=[(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])]
    for q in menu:
        X=core.certificate(*q);u,G,L=balance(Q(q[-1]));X.update(y_short_balance=str(u),balanced_row_upper=str(G),balanced_longs_log_upper=str(L),rounding_log_constant=66)
        print(json.dumps(X,sort_keys=True),flush=True)
