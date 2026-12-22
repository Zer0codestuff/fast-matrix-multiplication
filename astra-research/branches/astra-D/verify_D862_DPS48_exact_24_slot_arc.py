#!/usr/bin/env python3
"""Find/replay an exact rational chart attaining the minimum moving slots."""
from pathlib import Path
import numpy as np
from sympy import Matrix, Symbol, QQ, factor, cancel, eye
from sympy.polys.matrices import DomainMatrix
from fractions import Fraction
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),_=map(ints,zip(*load()))
    z[0]=np.column_stack((U,V));z[2]+=z[1];z[1]+=z[0]
    K=json.loads(Path('verify-D862-DPS48-arc-minimal-moving-slots.json').read_text())['example_frozen_slots']
    t=Symbol('t');field=QQ.frac_field(t);tt=field.from_sympy(t);s=1+tt
    rows={}
    for j,k in enumerate(K):
        for q in range(16):
            p1,p2=divmod(q,4);rr={};ss={}
            # U_num G - (1+t)*mu*U0 = 0
            for b in range(4):
                x=z[:,k,p1*4+b].tolist()
                v=field.zero
                for c in x[::-1]:v=v*tt+c
                if v:rr[b*4+p2]=v
            v=-int(U[k,q])*s
            if v:rr[16+j]=v
            if rr:rows[32*j+q]=rr
            # (1+t) G V0 - mu V_num = 0
            for b in range(4):
                v=int(V[k,b*4+p2])*s
                if v:ss[p1*4+b]=v
            x=z[:,k,16+q].tolist()
            v=field.zero
            for c in x[::-1]:v=v*tt-c
            if v:ss[16+j]=v
            if ss:rows[32*j+16+q]=ss
    size=(32*len(K),16+len(K))
    M=DomainMatrix(rows,size,field)
    E=M.nullspace().to_Matrix()
    print('kernel dimension',E.rows,flush=True)
    if E.rows!=1:
        out=dict(exact_solution_status='kernel_dimension_not_one',dim=E.rows)
    else:
        rr=[factor(v/E[0,15])for v in E[0,:]]
        assert all(v.subs(t,0)==(int(i%5==0)if i<16 else 1)for i,v in enumerate(rr))
        assert all(sum((c*field.from_sympy(rr[i])for i,c in row.items()),field.zero)==0 for row in rows.values())
        G=Matrix(4,4,rr[:16]);d=factor(G.det());assert d.subs(t,0)==1
        GI=G.inv()
        moves=[]
        for i in range(48):
            if i in K:continue
            u=Matrix(4,4,[sum(int(z[j,i,k])*t**j for j in range(3))for k in range(16)])
            v=Matrix(4,4,[sum(int(z[j,i,k])*t**j for j in range(3))for k in range(16,32)])
            pu=(u*G).applyfunc(cancel);pv=(GI*v).applyfunc(cancel)
            p0=next(k for k in range(16)if U[i,k]);m=cancel(pu[p0]/(int(U[i,p0])*(1+t)))
            if any(cancel(pu[k]-int(U[i,k])*m*(1+t))for k in range(16))or any(cancel(pv[k]*m-int(V[i,k])*(1+t))for k in range(16)):moves.append(i)
        assert len(moves)==24
        out=dict(exact_solution_status='verified_rational_arc_24_frozen',frozen=K,
                 moving_labels=moves,gauge_matrix=[str(v)for v in rr[:16]],gauge_det=str(d),
                 reciprocal_slot_scalars=[str(v)for v in rr[16:]],symbolic_zero_equations=32*len(K))
    d=json.dumps(out,indent=2)+'\n';Path('verify-D862-DPS48-exact-24-slot-arc.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
