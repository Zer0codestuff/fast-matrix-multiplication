#!/usr/bin/env python3
"""Exact search of point base physical reflection exchanging the two input legs.

This is an exhaustive Q/characteristic-zero frame search once a source 5-point
frame from the finite rank-one column palette is chosen. A genuine equivalence
must land on one of the checked frames. Modular mismatches reject candidates
whose five target points are invertible/frame-preserving mod GOOD prime; direct
Q checks on any exceptional frame avoid a conclusion from a bad prime.
"""
from pathlib import Path
import numpy as np
from sympy import Matrix
from itertools import permutations
from collections import Counter
import json,hashlib
from audit_D876_LiWangHu_accurate_orbit_match import findmaps,norm,tomod,read,lines,P

def main():
    _,A=read();pick=[1,0,2];D=A[pick].transpose(0,1,3,2)
    maps=[findmaps(D[j],A[j],D[(j-1)%3],A[(j-1)%3])for j in range(3)]
    print('candidate maps',list(map(len,maps)),flush=True)
    fixed=[]
    for j in range(3):
        U=tomod(D[j]);A1=tomod(A[j])
        DD={norm(x):k for k,x in enumerate(A1)};assert len(DD)==48
        out={}
        for a,(G,J,GQ) in enumerate(maps[j]):
            X=G@U
            for b,(H,K,HQ) in enumerate(maps[(j+1)%3]):
                Y=(X@K)%P
                z=tuple(DD.get(norm(x),-1)for x in Y)
                if -1 not in z:out.setdefault(z,[]).append((a,b))
        fixed.append(out)
    print('projective matches',list(map(len,fixed)),flush=True)
    n=0
    for x in set(fixed[0])&set(fixed[1])&set(fixed[2]):
        for a,b in fixed[0][x]:
            for c,f in fixed[1][x]:
                if c!=b or (f,a) not in fixed[2][x]:continue
                GX=[maps[k][i][2]for k,i in enumerate((a,b,f))];IX=[x0.inv()for x0 in GX]
                ratios=[]
                for i,j in enumerate(x):
                    r=[]
                    for k in range(3):
                        y=GX[k]*Matrix(D[k,i])*IX[(k+1)%3]
                        z=Matrix(A[k,j]);h=next(l for l,v in enumerate(z)if v)
                        q=y[h]/z[h]
                        if y!=q*z:break
                        r.append(q)
                    if len(r)!=3 or r[0]*r[1]*r[2]!=1:break
                    ratios.append(r)
                if len(ratios)!=48:continue
                n+=1
                doc=dict(orientation=pick,transpose_each=True,term_permutation=x,physical_gauges=[list(map(str,g))for g in GX],atom_factor_ratios=[list(map(str,r))for r in ratios],exact='yes')
                txt=json.dumps(doc,indent=2)+'\n';Path('scout-D882-DPS48-axis-reflection-'+str(n)+'.json').write_text(txt)
                print(hashlib.sha256(txt.encode()).hexdigest(),x[:8])
    print(n)
if __name__=='__main__':main()
