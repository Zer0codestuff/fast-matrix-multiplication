#!/usr/bin/env python3
"""Prove a rank-one matrix in the widened UV span has at most one label."""
from itertools import combinations,combinations_with_replacement
from pathlib import Path
from fractions import Fraction
from math import gcd,lcm
import numpy as np
from flint import nmod_mat,fmpq_mat
import hashlib,json
from scout_D868_DPS48_wide_space_label_isolation import data,mod
from verify_D866_DPS48_packet_arc_quotient_depth import piv
from verify_D858_fixed_output_dps_tangent import rec

def rat(x):return Fraction(str(x))
def canon(z):
    g=gcd(*z)
    if not g:return None
    if next(x for x in z if x)<0:g=-g
    return tuple(int(x)//g for x in z)
def exact_gate(B,qs,i,F):
    O=[z for j,v in enumerate(F) if j!=i for z in v]
    row=piv(list(map(list,zip(*O))),1009);assert len(row)==35
    C=[[O[j][k]for k in qs]for j in row]+[B[i,qs].tolist()]
    lam= fmpq_mat(36,36,[int(x)for r in C for x in r]).solve(fmpq_mat(36,1,[0]*35+[1]))
    L=np.array([rat(x)for x in lam.entries()],dtype=object)
    v=B[:,qs]@L
    assert list(v[:24])==[int(i==j)for j in range(24)]
    assert not any(np.array(O,dtype=object)[:,qs]@L)
    den=lcm(*(x.denominator for x in v))
    return np.array([int(x*den) for x in v],dtype=np.int64),den

def main():
    K,base,F=data();p0=1009
    row=base+[r for v in F for r in v]
    is0=piv(list(map(list,zip(*row))),p0)
    assert is0[:24]==list(range(24))and len(is0)==36
    B=np.array([row[i]for i in is0],dtype=np.int64)
    Q=B.reshape(36,16,16);qs=piv(B.tolist(),p0)
    gates=[exact_gate(B,qs,i,F)for i in range(24)]
    monos=np.array(list(combinations_with_replacement(range(36),2)));u,v=monos.T
    rows={};max0=0
    for i,j in combinations(range(16),2):
        for k,l in combinations(range(16),2):
            a,b,s,t=[Q[:,x,y]for x,y in [(i,k),(j,l),(j,k),(i,l)]]
            r=(a[u]*b[v]-s[u]*t[v]+(u!=v)*(b[u]*a[v]-t[u]*s[v])).tolist()
            z=canon(r)
            if z is not None and z not in rows:
                rr=next(q//d for q,d in zip(r,z)if d)
                assert [vv*rr for vv in z]==r
                rows[z]=(i,j,k,l,rr)
    rr=list(rows);R=np.array(rr,dtype=np.int64)
    ids=piv(R.T.tolist(),p0)
    Bm=R[ids];ic=piv(Bm.tolist(),p0)
    print('deduplicated minors, basis size',len(rows),len(ids),flush=True)
    T=[]
    for i,j in combinations(range(24),2):
        a,b=gates[i][0],gates[j][0]
        T.append(canon((a[u]*b[v]+(u!=v)*b[u]*a[v]).tolist()))
    T=np.array(T,dtype=np.int64)
    # Solve all row-span coefficients with CRT until the exact check.
    M=1;D=None;got={};mat=Bm[:,ic]
    for p in (65521,65519,65497,65479,65449,65447,65437,65423):
        try:E=mod(mat%p,p).inv()
        except ZeroDivisionError:continue
        X=mod(T[:,ic]%p,p)*E
        z=list(map(int,X.entries()))
        if D is None:D=z
        else:
            c=pow(M,-1,p)
            D=[x+M*((y-x)*c%p) for x,y in zip(D,z)]
        M*=p
        for i in range(len(T)):
            if i in got:continue
            u0=[rec(w,M)for w in D[i*len(ids):(i+1)*len(ids)]]
            if None in u0:continue
            den=lcm(*(x.denominator for x in u0));V0=[int(x*den)for x in u0]
            vmax=max(map(abs,V0));mmax=int(np.max(np.abs(Bm)))
            if vmax*mmax*len(V0)>2**60 or den*int(np.max(np.abs(T[i])))>2**60:
                V=np.array(V0,dtype=object)
                if np.any(V@Bm.astype(object)-den*T[i].astype(object)):continue
            elif np.any(np.array(V0,dtype=np.int64)@Bm-den*T[i]):continue
            got[i]=dict(den=den,coeff=[[j,v]for j,v in enumerate(V0)if v])
        print('CRT',p,'verified',len(got),flush=True)
        if len(got)==len(T):break
    assert len(got)==276
    doc=dict(labels=K,ambient_basis_indices=is0,gate_functionals=[dict(vector=v.tolist(),den=d)for v,d in gates],
             raw_minors_in_basis=[rows[rr[i]]for i in ids],pivot_monomial_indices=ic,
             ordered_gate_quad_certificates=[got[i]for i in range(276)],status='all_276_exact')
    d=json.dumps(doc,indent=2)+'\n';Path('verify-D868-DPS48-wide-space-label-isolation.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),len(ids),len(got),flush=True)
if __name__=='__main__':main()
