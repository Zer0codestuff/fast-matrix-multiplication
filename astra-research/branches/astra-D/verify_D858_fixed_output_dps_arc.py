#!/usr/bin/env python3
"""Replay the symbolic DPS fixed-output arc, orbit test, and pair-rank gates."""
from itertools import product,combinations
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from flint import nmod_mat,fmpz_poly
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def det(M):
    A=[x.copy() for x in M];n=len(A);prev=fmpz_poly([1]);sign=1
    for j in range(n-1):
        p=next((k for k in range(j,n)if A[k][j]),None)
        if p is None:return fmpz_poly()
        if p!=j:A[p],A[j]=A[j],A[p];sign=-sign
        e=A[j][j]
        for r in range(j+1,n):
            v=A[r][j]
            for t in range(j+1,n):
                z=A[r][t]*e-v*A[j][t]
                if prev!=1:
                    z,rem=divmod(z,prev);assert not rem
                A[r][t]=z
            A[r][j]=fmpz_poly()
        prev=e
    return sign*A[-1][-1]

def coeff(q):return [int(v)for v in q.coeffs()]
def den_strip(z):
    p=fmpz_poly([1,1])
    while z and not z(-1):z=z//p
    return z

def pair_cols(A,B):
    return [[A[i][x]*B[i][y]for i in range(48)]for x,y in product(range(16),repeat=2)]

def certificates(A,B):
    M=pair_cols(A,B);g=fmpz_poly();info=[]
    for q in (0,1,-2,2,-3,3,7,-4,19):
        # If branch chart special points are needed, gcd roots from these
        # exact minors suffice as a finite candidate to inspect.
        V=[[int(x(q))for x in r]for r in M]
        mod=1009;E,r=nmod_mat(48,256,np.array(V,dtype=np.int64).T.flatten().tolist(),mod).rref()
        if r<48:continue
        ix=[next(k for k in range(256)if E[j,k])for j in range(48)]
        d=det([M[j]for j in ix]);assert d and int(d(q))%mod
        g=g.gcd(den_strip(d))
        info.append(dict(t_for_selecting_rows=q,row_indices=ix,degree=int(d.degree()),after_strip_gcd=coeff(g)))
        if g.degree()==0:break
    return dict(minors=info,remaining_polynomial=coeff(g),gcd_degree=int(g.degree()))

def collisions(A):
    text=[];checked=0
    for i,j in combinations(range(48),2):
        g=fmpz_poly()
        for p,q in combinations(range(16),2):
            z=A[i][p]*A[j][q]-A[i][q]*A[j][p]
            if z:g=g.gcd(den_strip(z))
            if g.degree()==0:break
        checked+=1
        if g.degree()!=0: text.append(dict(pair=[i,j],candidate=coeff(g)))
    return dict(pairs=checked,exceptional=text)

def outer_stabilizer(W):
    a=W.reshape(48,4,4);cols=[]
    for j,k in product(range(4),repeat=2):
        B=np.zeros((4,4),dtype=np.int64);B[j,k]=1
        cols.append((B@a).reshape(-1))
    for j,k in product(range(4),repeat=2):
        B=np.zeros((4,4),dtype=np.int64);B[j,k]=1
        cols.append((-a@B).reshape(-1))
    for i in range(48):
        z=np.zeros((48,4,4),dtype=np.int64);z[i]=-a[i];cols.append(z.reshape(-1))
    r=nmod_mat(768,80,np.column_stack(cols).reshape(-1).tolist(),1009).rank()
    assert r<=78
    return dict(variables=80,exact_scalar_tangent_dim_at_least=2,rank_lower_mod1009=r)

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    assert all(z['den']==1 for z in j)
    v=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:v[k+1].reshape(-1)[i]=x
    q1=v[1].copy();q2=v[2].copy()
    assert all(z['entries']==[[int(i),int(x*((-1)**z['order']))]for i,x in enumerate(q2.reshape(-1))if x]for z in j[1:])
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    base=np.column_stack((U,V));v[0]=base;v[2]+=v[1];v[1]+=base
    m=np.zeros((5,16,16,16),dtype=np.int64)
    for i,h in product(range(3),repeat=2):m[i+h]+=np.einsum('ti,tj,tk->ijk',v[i,:,:16],v[h,:,16:],W)
    for i,o in enumerate([1,2,1,0,0]):assert np.array_equal(m[i],o*m[0])
    P=[[fmpz_poly(v[:,k,x].tolist())for x in range(32)]for k in range(48)]
    A,B=[list(map(list,z))for z in zip(*[(p[:16],p[16:])for p in P])]
    C=[[fmpz_poly([int(x)])for x in w]for w in W]
    P0=fmpz_poly([1,1]);phi=fmpz_poly()
    for a,b,w in zip(A,B,C):phi+=sum(x*x for x in a)*sum(x*x for x in b)*sum(x*x for x in w)
    expected=16*fmpz_poly([32,64,57,26,9])*P0**2*du**2*dv**2*dw**2
    assert phi==expected
    out=dict(arc='base+t*q1+t^2*q2/(1+t)',coefficient_comparisons=5*4096,
             exact_Phi_delta='16*t^2*(9*t^2+26*t+25)/(1+t)^2',
             projective_W_outer_stabilizer=outer_stabilizer(W),
             shared_factor_scout={'U':collisions(A),'V':collisions(B),'W':collisions(C)})
    print('collisions',out['shared_factor_scout'],flush=True)
    out['pairspan_exact_minors']={}
    for name,p,q in [('UV',A,B),('VW',B,C),('WU',C,A)]:
        out['pairspan_exact_minors'][name]=certificates(p,q)
        print(name,out['pairspan_exact_minors'][name]['remaining_polynomial'],flush=True)
    d=json.dumps(out,indent=2)+'\n';Path('verify-D858-fixed-output-dps-arc.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
