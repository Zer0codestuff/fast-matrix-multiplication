#!/usr/bin/env python3
"""Global rank-one classification on every nonzero label chart."""
import json,hashlib
from itertools import combinations,combinations_with_replacement
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,lcm
import numpy as np
from flint import fmpq_mat,fmpz_poly
from scout_D868_DPS48_wide_space_label_isolation import data,mod
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def asQ(x):return Q(str(x))
def canon(z):
    g=gcd(*z)
    if not g:return None
    if next(x for x in z if x)<0:g=-g
    return tuple(int(x)//g for x in z)

def data_exact():
    K,base,F=data()
    d=json.loads(Path('verify-D868-DPS48-wide-space-label-isolation.json').read_text())
    row=base+[r for v in F for r in v]
    B=np.array([row[i]for i in d['ambient_basis_indices']],dtype=np.int64)
    G=d['gate_functionals'];s=lcm(*(x['den']for x in G))
    gates=np.array([[v*(s//x['den'])for v in x['vector']]for x in G],dtype=np.int64)
    # First 24 gates take identity values after division by s.
    assert np.array_equal(gates[:,:24],s*np.eye(24,dtype=np.int64))
    R=s*B[24:]-gates[:,24:].T@B[:24]
    return K,base,F,B,gates,s,R

def main():
    K,base,F,B,gates,s,R=data_exact();p=1009
    pairs=np.array(list(combinations_with_replacement(range(13),2)));u,v=pairs.T
    results=[]
    for i,k in enumerate(K):
        curve=np.array(F[i],dtype=np.int64)
        C0=np.vstack((B[i],R));qs=piv(C0.tolist(),p);assert len(qs)==13
        im=fmpq_mat(13,13,C0[:,qs].flatten().tolist()).inv()
        cc=fmpq_mat(len(curve),13,curve[:,qs].flatten().tolist())*im
        co=np.array(list(map(asQ,cc.entries())),dtype=object).reshape(-1,13)
        assert np.array_equal(co@C0.astype(object),curve.astype(object))
        rref,r=cc.rref();assert r==len(curve)
        pivs=[next(j for j in range(13)if rref[k,j])for k in range(r)]
        C=C0.reshape(13,16,16);rows={}
        for a,b in combinations(range(16),2):
            for c,e in combinations(range(16),2):
                x,y,z,t=[C[:,w,q]for w,q in [(a,c),(b,e),(b,c),(a,e)]]
                raw=(x[u]*y[v]-z[u]*t[v]+(u!=v)*(y[u]*x[v]-t[u]*z[v])).tolist()
                vv=canon(raw)
                if vv is not None and vv not in rows:
                    d0=next(q//d for q,d in zip(raw,vv)if d)
                    assert [d0*q for q in vv]==raw
                    rows[vv]=(a,b,c,e,d0)
        K0=list(rows);Rm=np.array(K0,dtype=np.int64)
        ir=piv((Rm%p).T.tolist(),p);Mb=Rm[ir]
        ic=piv((Mb%p).tolist(),p)
        L=[];X=[]
        for j in range(13):
            if j in pivs:continue
            f=[Q(0) for _ in range(13)];f[j]=Q(1)
            for k1,q in enumerate(pivs):f[q]=-asQ(rref[k1,j])
            den=lcm(*(v.denominator for v in f));f=[int(v*den)for v in f]
            assert not any(co@np.array(f,dtype=object))
            X.append(f+[0]*(91-13))
        X=np.array(X,dtype=np.int64)
        ri=fmpq_mat(len(ir),len(ir),Mb[:,ic].T.flatten().tolist())
        rhs=fmpq_mat(len(ir),len(X),X[:,ic].T.flatten().tolist())
        P=ri.solve(rhs).transpose()
        PP=np.array(list(map(asQ,P.entries())),dtype=object).reshape(len(X),len(ir))
        assert np.array_equal(PP@Mb.astype(object),X.astype(object))
        # Parametrized point is of degree one or two and spans r=degree+1.
        # For a plane-conic, show a nonzero minor when restricting all plane coefficients.
        # Because all coefficients are from a rank-one polynomial curve, any
        # nonzero restriction cuts out the single standard conic equation.
        conic=None
        if r==3:
            T=curve.reshape(3,16,16)
            for a,b in combinations(range(16),2):
                if conic is not None:break
                for c,e in combinations(range(16),2):
                    x,y,z,t=[T[:,w,q]for w,q in [(a,c),(b,e),(b,c),(a,e)]]
                    m,n=np.array(list(combinations_with_replacement(range(3),2))).T
                    v0=x[m]*y[n]-z[m]*t[n]+(m!=n)*(y[m]*x[n]-t[m]*z[n])
                    if np.any(v0):
                        assert list(v0)==[0,0,int(v0[2]),-int(v0[2]),0,0]
                        conic=[a,b,c,e,int(v0[2])];break
            assert conic is not None
        else:assert r==2
        ans=dict(slot=k,curve_parameter_degree=r-1,gate_values_on_polynomial_coefficients=list(map(str,co[:,0])),
                 selected_minor_rank=len(ir),minor_rows=[rows[K0[j]]for j in ir],
                 label_locus_linear_forms=X[:,:13].tolist(),
                 exact_dual_coefficients=[[[j,str(x)]for j,x in enumerate(z)if x]for z in PP],conic_minor=conic)
        results.append(ans)
        print(k,r,len(ir),ans['gate_values_on_polynomial_coefficients'],flush=True)
    s0=json.dumps(results,indent=2)+'\n';Path('verify-D869-DPS48-wide-space-label-loci.json').write_text(s0)
    print(hashlib.sha256(s0.encode()).hexdigest(),len(results),flush=True)
if __name__=='__main__':main()
