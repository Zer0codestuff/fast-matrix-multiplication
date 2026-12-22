#!/usr/bin/env python3
"""Prove the two printed DPS arcs coincide after gauges/reparameterization."""
import json,hashlib
from pathlib import Path
import numpy as np
from sympy import Matrix,QQ,factor,cancel,eye,Rational
from sympy.polys.matrices import DomainMatrix
from audit_D876_LiWangHu_public_arc_palette import parse
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def run():
    t,T=parse();F=QQ.frac_field(t)
    eq=json.loads(Path('audit-D876-LiWangHu-accurate-orbit-match.json').read_text())
    assert eq['orientation']==[1,2,0] and not eq['transpose_each']
    G=[Matrix(4,4,[Rational(v)for v in x])for x in eq['physical_gauges']]
    GI=[g.inv()for g in G]
    ratios=[[Rational(v)for v in a]for a in eq['atom_factor_ratios']]
    L=[None]*48
    for i,k in enumerate(eq['term_permutation']):
        L[k]=[(G[j]*Matrix(4,4,T[i][(j+1)%3])*GI[(j+1)%3]/ratios[i][j]).applyfunc(cancel)for j in range(3)]
    groups=[[(0,31,12),(12,0,0),(31,12,31)],[(0,12,12),(12,28,0),(28,0,28)]]
    invariants=[]
    for group in groups:
        a=1
        for i,j,k in group:a*= (L[i][0]*L[j][1]*L[k][2]).trace()
        invariants.append(factor(a))
    a,b=invariants;assert cancel(a*b)==1
    print('Li invariant a=1+t_D858 is',a,flush=True)
    s=a-1
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V))
    A=[]
    for i in range(48):
        expected=Matrix(4,4,[Rational(x,dw)for x in W[i]])
        assert L[i][2]==expected
        xyz=[cancel(int(Z[0,i,k])+int(Z[1,i,k])*s+int(Z[2,i,k])*s*s/a)for k in range(32)]
        A.append([Matrix(4,4,xyz[:16])/du,Matrix(4,4,xyz[16:])/dv,expected])
    # L_U G = mu A_U, G A_V = mu L_V, all rows exact over Q(t).
    rows={}
    for i in range(48):
        x,y,_=L[i];u,v,_=A[i]
        for j in range(16):
            p1,p2=divmod(j,4);rr={};ss={}
            for b0 in range(4):
                z=F.from_sympy(x[p1,b0])
                if z:rr[b0*4+p2]=z
                z=F.from_sympy(v[b0,p2])
                if z:ss[p1*4+b0]=z
            z=F.from_sympy(-u[p1,p2])
            if z:rr[16+i]=z
            z=F.from_sympy(-y[p1,p2])
            if z:ss[16+i]=z
            if rr:rows[32*i+j]=rr
            if ss:rows[32*i+16+j]=ss
    M=DomainMatrix(rows,(1536,64),F)
    N=M.nullspace().to_Matrix()
    assert N.rows==1
    sol=[factor(q/N[0,15])for q in N[0,:]]
    H=Matrix(4,4,sol[:16]);d=factor(H.det());assert d
    assert all(f!=0 for f in sol[16:])
    check=[F.from_sympy(x)for x in sol]
    assert all(sum((c*check[i]for i,c in row.items()),F.zero)==0 for row in rows.values())
    assert all(z.subs(t,Rational(1,4))==1 for z in sol[16:]) and H.subs(t,Rational(1,4))==eye(4)
    out=dict(confirmed_already_published_arc='arxiv:2607.15069v2 Appendix A',
             parameter_a=str(a),parameter_t_D858=str(factor(s)),reciprocal_a=str(b),
             variable_middle_gauge=list(map(str,sol[:16])),det=str(d),
             reciprocal_term_scales=list(map(str,sol[16:])),exact_coefficient_checks=1536)
    d0=json.dumps(out,indent=2)+'\n';Path('audit-D876-LiWangHu-global-arc-equivalence.json').write_text(d0)
    print(hashlib.sha256(d0.encode()).hexdigest(),a,d,flush=True)
if __name__=='__main__':run()
