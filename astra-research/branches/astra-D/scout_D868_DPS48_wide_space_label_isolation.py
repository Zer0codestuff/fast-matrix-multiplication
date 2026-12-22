#!/usr/bin/env python3
"""Rank-one equations and label gates in the D866 enlarged UV space."""
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import numpy as np
from flint import nmod_mat,fmpz_poly
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D858_fixed_output_dps_arc import det
from verify_D866_DPS48_packet_arc_quotient_depth import piv
from verify_D823_DPS48_stochastic_rounding_variance import load

def data():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    t=fmpz_poly([0,1]);d=2*(t+1);zero=fmpz_poly()
    G0=[[d,t,t,zero],[zero,d-t,-t,zero],[zero,-t,d-t,zero],[zero,t,t,d]]
    adj=[[(-1)**(a+b)*det([[G0[i][j]for j in range(4)if j!=a]for i in range(4)if i!=b])for b in range(4)]for a in range(4)]
    def re(x):return [list(x[i:i+4])for i in range(0,16,4)]
    def mm(A,B):return [sum(a*b for a,b in zip(x,y))for x in A for y in zip(*B)]
    def sim(v):
        g=fmpz_poly()
        for z in v:g=g.gcd(z)
        return [(z//g)for z in v]
    P=[[fmpz_poly(Z[:,i,x].tolist())for x in range(32)]for i in K]
    X=[sim(mm(re(z[:16]),G0))for z in P];Y=[sim(mm(adj,re(z[16:])))for z in P]
    T=[[x*y for x in a for y in b]for a,b in zip(X,Y)]
    base=[np.outer(U[i],V[i]).reshape(-1).tolist()for i in K]
    F=[[[int(z[k])for z in v]for k in range(max(z.degree()for z in v)+1)]for v in T]
    return K,base,F

def mod(Z,p=1009):
    return nmod_mat(*Z.shape,Z.reshape(-1).tolist(),p)

def scout():
    K,base,F=data();p=1009
    row=base+[r for v in F for r in v]
    is0=piv(list(map(list,zip(*row))),p)
    assert is0[:24]==list(range(24))and len(is0)==36
    B=np.array([row[i]for i in is0],dtype=np.int64)
    Q=B.reshape(36,16,16)%p;qs=piv(B.tolist(),p);inv=mod(B[:,qs]%p).inv()
    FS=[np.array(list(map(int,(mod(np.array(f,dtype=np.int64)[:,qs]%p)*inv).entries()))).reshape(len(f),36)for f in F]
    gates=[]
    for i in range(24):
        N,nn=mod(np.vstack([v for j,v in enumerate(FS)if j!=i])).nullspace()
        assert nn==1 and N[i,0]
        g=np.array([int(N[k,0]/N[i,0])for k in range(36)])
        assert np.array_equal(g[:24],np.eye(24,dtype=np.int64)[i]);gates.append(g)
    mono=np.array(list(combinations_with_replacement(range(36),2)));u,v=mono.T
    rows=[];names=[]
    for i,j in combinations(range(16),2):
        for k,l in combinations(range(16),2):
            a,b,s,t=[Q[:,x,y]for x,y in [(i,k),(j,l),(j,k),(i,l)]]
            v0=(a[u]*b[v]-s[u]*t[v]+(u!=v)*(b[u]*a[v]-t[u]*s[v]))%p
            if np.any(v0):rows.append(v0);names.append((i,j,k,l))
    N=mod(np.array(rows));K0,n=N.nullspace()
    print('kernel',n,flush=True)
    results=[]
    Todo=[]
    for i,j in combinations(range(24),2):
        a,b=gates[i],gates[j]
        Todo.append((a[u]*b[v]+(u!=v)*b[u]*a[v])%p)
    E=mod(np.array(Todo))*K0
    non=[(K[i],K[j])for h,(i,j) in enumerate(combinations(range(24),2))if any(E[h,k]for k in range(n))]
    print('not in quad ideal',len(non),non[:25],flush=True)

if __name__=='__main__':scout()
