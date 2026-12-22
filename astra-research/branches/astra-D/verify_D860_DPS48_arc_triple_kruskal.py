#!/usr/bin/env python3
"""Exhaust all 3-slot Kruskal degeneracies on the D858 rational arc."""
from itertools import combinations, product
from pathlib import Path
import numpy as np
from flint import fmpz_poly
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D858_fixed_output_dps_arc import den_strip,coeff
from verify_D823_DPS48_stochastic_rounding_variance import load

def rank3s(A):
    checked=0;bad={};pivcount=[]
    for i,j in combinations(range(48),2):
        if j==47:continue
        X,Y=A[i],A[j]
        T=[[X[p]*Y[q]-X[q]*Y[p] for q in range(16)]for p in range(16)]
        keys=sorted([(den_strip(T[x][y]).degree(),x,y)for x,y in combinations(range(16),2)if T[x][y]])
        g=fmpz_poly();piv=[]
        for _,p,q in keys:
            f=g.gcd(den_strip(T[p][q]))
            if f.degree()!=g.degree():piv.append((p,q));g=f
            if g.degree()==0:break
        assert g.degree()==0
        pivcount.append(len(piv))
        for k in range(j+1,48):
            checked+=1
            g=fmpz_poly();Z=A[k]
            for p,q in piv:
                for s in range(16):
                    if s in (p,q):continue
                    f=T[p][q]*Z[s]+T[q][s]*Z[p]+T[s][p]*Z[q]
                    if f:g=g.gcd(den_strip(f))
                    if g.degree()==0:break
                if g.degree()==0:break
            if g.degree()!=0:bad[(i,j,k)]=g
    return checked,bad,max(pivcount)

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    P=[[fmpz_poly(Z[:,i,x].tolist())for x in range(32)]for i in range(48)]
    A,B=[list(map(list,z))for z in zip(*[(p[:16],p[16:])for p in P])]
    C=[[fmpz_poly([int(x)])for x in w]for w in W]
    R=[];allS=[]
    for tag,T in zip('UVW',(A,B,C)):
        n,d,m=rank3s(T);assert n==17296
        R.append(dict(axis=tag,triples=n,maybe_dependent=len(d),always_dependent=sum(not x for x in d.values()),
                      max_pivots_for_pairs=m,polynomials=[(list(k),coeff(v))for k,v in sorted(d.items())]))
        allS.append(d)
        print(tag,n,len(d),sum(not x for x in d.values()),m,flush=True)
    truth=[]
    for i,j in combinations(range(3),2):
        A,B=allS[i],allS[j];K=A.keys()&B.keys();bad=[]
        for key in sorted(K):
            g=A[key].gcd(B[key])
            if g.degree()!=0:bad.append([list(key),coeff(g)])
        truth.append(dict(axis_pair=['UVW'[i],'UVW'[j]],common_candidate_triples=len(K),
                          common_root_triples=len(bad),exceptions=bad))
        print(truth[-1] if len(bad)<5 else (i,j,len(bad),bad[:4]),flush=True)
    out=dict(axes=R,simultaneous_deficiencies=truth)
    d=json.dumps(out,indent=2)+'\n';Path('verify-D860-DPS48-arc-triple-kruskal.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),flush=True)
if __name__=='__main__':main()
