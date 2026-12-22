#!/usr/bin/env python3
"""Replay strict overlap invariant and both signed-gap cases on a (2,3,2)/11 tape."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import numpy as np
import json, hashlib
from verify_D851_embedded_trace_variance import had

def sq(m):return sum(x*x for x in m.flat)
def tr(m):return sum(m[i,i] for i in range(len(m)))
def symm_orth():
    # b=3 uniform flat unit row is impossible rationally; use the exact
    # Householder matrix I-(2/3)11^T and prepermuted Walsh-s.
    v=np.eye(3,dtype=np.int64)-Q(2,3)*np.ones((3,3),dtype=np.int64)
    assert np.array_equal(v@v.T,np.eye(3,dtype=np.int64))
    ans=[]
    for s in (1,4,16):
        d=3*s;U=np.kron(v,had(s)*Q(1,isqrt(s)))
        assert np.array_equal(U@U.T,np.eye(d,dtype=np.int64))
        omega=sum(x**4 for x in U.flat);target=Q(3*d,d+2)
        assert omega==Q(11,9)<target
        p=(target-omega)/(d-omega)
        assert p*Q(1,d)+(1-p)*omega/d**2==Q(3,d*(d+2))
        assert (1-p)*(d-omega)/(d*d*(d-1))==Q(1,d*(d+2))
        ans.append(dict(s=s,axis_probability=str(p),basis_fourth_mass=str(omega),target_mass=str(target)))
    return ans

def exact_bank():
    scope={};src=Path('audit_D786_strassen_sharp_schatten.py').read_text()
    exec(compile(src.split('def rank1_int(',1)[0], 'D786-formula-pins', 'exec'),scope)
    bank=[]
    for U,V,W in scope['bank']:
        assert all(x.b==0 for m in (U,V,W) for row in m for x in row)
        U,V,W=[[[x.a for x in row] for row in m] for m in (U,V,W)]
        u=np.zeros((2,3),dtype=object);v=np.zeros((3,2),dtype=object)
        u[:,:2]=U;v[:2,:]=V
        bank.append((u,v,np.array(W,dtype=object)))
    for i,j in product(range(2),repeat=2):
        u=np.zeros((2,3),dtype=object);v=np.zeros((3,2),dtype=object);w=np.zeros((2,2),dtype=object)
        u[i,2]=v[2,j]=w[j,i]=1;bank.append((u,v,w))
    return bank

def upper_and_lower(T,s):
    Φ,Ψ=T
    a,b,c=2,3,2;D=b*s;J=Q((D-1)*(D+2),2);K=Q(D*(D-1),2)
    A=Q(Φ,a*c*b*b);B=Q(Ψ,a*c*b*b);gap=A-B
    assert gap>0
    z=s*(Ψ-Q(Φ,b))/(a*c*J)
    C=s*max(((Φ+Ψ)/2-Ψ/b)/J,(Φ-Ψ)/(2*K))/(a*c)
    if z>=0:
        t=z/gap
        lo=A-z/D;up=A+t*C
        assert z+B*t==A*t
    else:
        t=-2*z/gap
        lo=A-t*C;up=A-z/D
        assert -z+B*t==t*(A+B)/2
    return dict(s=s,A=str(A),B=str(B),signed_T_to_P='+' if z>0 else '-' if z<0 else '0',
                T_weight=str(t),test_lower_mass=str(lo),test_upper_mass=str(up),
                lower_lyapunov_valid=bool(z>=0 or (t<=Q(1,2) and lo>=(A+B)/2)))

def main():
    T0=exact_bank()
    G=np.diag([Q(4),Q(1,4),Q(1)]);Gi=np.diag([Q(1,4),Q(4),Q(1)])
    tests=[]
    for name,T in [('ordinary_block_split',T0),('anisotropic_central_gauge',[(u@G,Gi@v,w)for u,v,w in T0])]:
        for i,k,l,j,t,r in product(range(2),range(3),range(3),range(2),range(2),range(2)):
            assert sum(u[i,k]*v[l,j]*w[t,r] for u,v,w in T)==int(k==l and i==r and j==t)
        Φ=sum(Q(sq(u)*sq(v)*sq(w)) for u,v,w in T)
        Ψ=sum(Q(sq(u@v)*sq(w)) for u,v,w in T)
        assert Ψ<Φ and len(T)==11
        tests.append(dict(fixture=name,Phi=str(Φ),Psi=str(Ψ),
                          coupled_inequality_fixtures=[upper_and_lower((Φ,Ψ),s) for s in (1,4,16,64,256,1024)]))
    assert tests[0]['coupled_inequality_fixtures'][-1]['signed_T_to_P']=='+'
    assert tests[1]['coupled_inequality_fixtures'][-1]['signed_T_to_P']=='-'
    assert all(t['coupled_inequality_fixtures'][-1]['lower_lyapunov_valid']for t in tests)
    o=dict(rectangular_format=[2,3,2],term_count=11,Brent_coefficients_per_fixture=144,
           non_power_of_two_central_design=symm_orth(),both_transition_signs=tests)
    d=json.dumps(o,indent=2)+'\n';Path('verify-D856-general-rectangular-vector-lift.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),json.dumps(o,indent=2))
if __name__=='__main__':main()
