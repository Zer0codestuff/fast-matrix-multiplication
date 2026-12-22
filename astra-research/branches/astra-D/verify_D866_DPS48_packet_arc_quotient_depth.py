#!/usr/bin/env python3
"""Exact pairspan quotient dimensions along the displayed 24-slot arc."""
from itertools import product,combinations
from pathlib import Path
import numpy as np
from flint import nmod_mat,fmpz_mat,fmpz_poly
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D858_fixed_output_dps_arc import det,coeff,den_strip
from verify_D823_DPS48_stochastic_rounding_variance import load

def strip(z):
    z=den_strip(z)
    p=fmpz_poly([0,1])
    while z and not z(0):z=z//p
    return z

def pair(A,B):
    return [[x*y for x in a for y in b]for a,b in zip(A,B)]

def piv(Z,p):
    A,r=nmod_mat(len(Z),len(Z[0]),[v for z in Z for v in z],p).rref()
    return [next(j for j in range(len(Z[0]))if A[i,j])for i in range(r)]

def certificate(A,B):
    S=A+B;g=fmpz_poly();steps=[]
    for t in (1,2,-2,3,-3,4,5,7,9):
        Z=[[int(x(t))for x in r]for r in S]
        ixs=piv(list(map(list,zip(*Z))),1009);jxs=piv([Z[i]for i in ixs],1009)
        assert len(ixs)==len(jxs)
        d=det([[S[i][j]for j in jxs]for i in ixs]);assert d and int(d(t))%1009
        g=g.gcd(strip(d));steps.append(dict(sample=t,rank=len(ixs),rows=ixs,cols=jxs,det_degrees=d.degree(),gcd=coeff(g)))
        if g.degree()==0:break
    return steps

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    K=json.loads(Path('verify-D862-DPS48-exact-24-slot-arc.json').read_text())['moving_labels']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    t=fmpz_poly([0,1]);d=2*(t+1);zero=fmpz_poly()
    G=[[d,t,t,zero],[zero,d-t,-t,zero],[zero,-t,d-t,zero],[zero,t,t,d]]
    adj=[[(-1)**(a+b)*det([[G[i][j]for j in range(4)if j!=a]for i in range(4)if i!=b])for b in range(4)]for a in range(4)]
    def re(x):return [list(x[i:i+4])for i in range(0,16,4)]
    def mm(A,B):return [sum(a*b for a,b in zip(x,y))for x in A for y in zip(*B)]
    P=[[fmpz_poly(Z[:,i,x].tolist())for x in range(32)]for i in K]
    A=[mm(re(z[:16]),G)for z in P];B=[mm(adj,re(z[16:]))for z in P]
    C=[[fmpz_poly([int(x)])for x in W[i]]for i in K]
    E=[[[fmpz_poly([int(x)])for x in u[i]]for i in K]for u in (U,V,W)]
    out={}
    for i,k in combinations(range(3),2):
        S=pair(E[i],E[k]);T=pair((A,B,C)[i],(A,B,C)[k])
        steps=certificate(S,T)
        c0=max(p.degree()for v in T for p in v)
        rows=[[int(x[j])for x in v]for v in T for j in range(c0+1)]
        rows+= [[int(x[0])for x in v]for v in S]
        ambient_rank=int(fmpz_mat(len(rows),256,[x for w in rows for x in w]).rank())
        o=dict(minors=steps,coefficient_span_rank=ambient_rank)
        out['UVW'[i]+'UVW'[k]]=o
        print('UVW'[i]+'UVW'[k],[(d['rank'],d['det_degrees'],d['gcd'])for d in steps],ambient_rank,flush=True)
    s=json.dumps(out,indent=2)+'\n';Path('verify-D866-DPS48-packet-arc-quotient-depth.json').write_text(s)
    print(hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
