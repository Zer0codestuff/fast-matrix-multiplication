#!/usr/bin/env python3
'''Complete projective pair contacts on the embedded five-term nonflip curve.'''
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import json,collections
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2168_exact_curve_multiway_circuit_census import basis_poly
from fmm_a1445_exact_finite_flip_breakpoints import roots


def main():
 src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))[-1];assert src==Z['source'];W,I=basis_poly();U=[[[Q(v.get(i,0))for i in range(36)]for v in t]for i,t in enumerate(F)if i not in set(Z['active'])];ids=[i for i in range(153)if i not in set(Z['active'])];m=len(U);L=[[(v,[Q(0)]*36)for v in t]for t in U]
 B=[[{int(i):Q(z)for i,z in D.items()}for D in v]for v in Z['bases']]
 for w in W:
    L.append([tuple([sum(v[k]*B[h][k].get(j,0)for k in range(len(v)))for j in range(36)]for v in w[h])for h in range(3)])
 assert len(L)==153
 move=[m+i for i in I];O=[];J=[];S=[]
 for i,j in combinations(range(len(L)),2):
    if i not in move and j not in move:continue
    for h in range(3):
        a,b=L[i][h];c,d=L[j][h];K=[k for k in range(36)if a[k]or b[k]or c[k]or d[k]]
        R0=[(a[k]*c[l]-a[l]*c[k],a[k]*d[l]+b[k]*c[l]-a[l]*d[k]-b[l]*c[k],b[k]*d[l]-b[l]*d[k])for k,l in combinations(K,2)]
        R=roots(R0)
        z=dict(i=i,j=j,h=h,outside_indices=[ids[k]for k in (i,j)if k<m],moving=[k-m for k in (i,j)if k>=m],axis_moves=[bool(any(b)),bool(any(d))]);
        if R is None:O.append(z)
        else:
            if any(t not in (-1,0)for t in R):z['t']=[str(t)for t in R if t not in (-1,0)];J.append(z)
            if Q(0)in R:S.append(z)
 print('moving five',move,'persistent',O,'new finite',J,'at0',len(S),flush=True)
 Path('FMM-A2175-full-153-curve-persistent-contacts-result.json').write_text(json.dumps(dict(source=src,alt_start=m,physical_ids=ids,moving=move,persistent=O,finite=J,at_zero=S),indent=2)+'\n')
if __name__=='__main__':main()
