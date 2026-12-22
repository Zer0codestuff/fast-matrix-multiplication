#!/usr/bin/env python3
"""Exact support/phase necessary constraints for two real period-11 orbit dyads."""
from itertools import product
import json
from functools import reduce
from math import gcd,lcm
from pathlib import Path
from verify_C1160_octonion_local_compression import rat_rref,rank

def phvec(t,orb=0):
    z=[0]*24
    for i,k in enumerate(t):z[12*orb+4*i+k//2]=(-1)**(k%2)
    return z

def eq_consistent(eq):
    if not eq:return True
    rows,rhs=list(zip(*eq));t,ps=rat_rref(list(zip(*rows)))
    for i in set(range(len(eq)))-set(ps):
        c=[u[i] for u in t[:len(ps)]]
        den=lcm(*(x.denominator for x in c)); coeff=[int(x*den) for x in c]
        if (den*rhs[i]-sum(x*rhs[j] for x,j in zip(coeff,ps)))%2:return False
    return True

def rat_zero_forces(rows,target):
    if not rows:return False
    R,ps=rat_rref(rows)
    y=list(target)
    for i,j in enumerate(ps):
        if y[j]:y=[u-y[j]*v for u,v in zip(y,R[i])]
    return not any(y)

def scan(T,ww,p):
    tr=[q for q in product(range(8),repeat=3) if sum(ww[i][q[i]] for i in range(3))%p==0];Y=[int(T[q].real/4) for q in tr];rep=[j for j,q in enumerate(tr) if q<tuple(t^1 for t in q)]
    good=sum((1<<j) for j in rep if Y[j]);bad=sum((1<<j) for j in rep if not Y[j]);full=good|bad
    # The expression above needs individual tr[j] for each summed bit.
    filters=[[sum((1<<j) for j in rep if tr[j][i]//2==k) for k in range(4)] for i in range(3)]
    ats=[[(sum(f[k] for k in range(4) if x[k]&1),sum(f[k] for k in range(4) if x[k]&2),x) for x in product((1,2,3),repeat=4)] for f in filters]
    v=[(phvec(q,0),phvec(q,1)) for q in tr]
    survivors=[];keep=0
    for (a0,a1,A),(b0,b1,B) in product(*ats[:2]):
        u=a0&b0;w=a1&b1
        if (u|w)&good != good:continue
        for c0,c1,C in ats[2]:
            x=u&c0;y=w&c1
            if (x|y)&good != good or (x^y)&bad:continue
            eq=[]
            for i in rep:
                m=((x>>i)&1)+2*((y>>i)&1)
                if m==0 or (m==3 and Y[i]):continue
                if m==3:eq.append(([a-b for a,b in zip(*v[i])],1))
                else:eq.append((v[i][m-1],int(Y[i]<0)))
            keep+=1
            if eq_consistent(eq):survivors.append(dict(A=A,B=B,C=C,covered_twice_good=(x&y&good).bit_count(),covered_twice_zero=(x&y&bad).bit_count(),equations=len(eq)))
    spans=[];tt=0
    for a,b,c in product(range(16),repeat=3):
        mask=(a,b,c); roles={}; m0=[];m1=[]; hit=True
        for j in rep:
            q=tr[j]; s=[i for i in range(3) if not ((mask[i]>>(q[i]//2))&1)]; x=Y[j]
            if len(s)>1:
                if x:hit=False;break
                continue
            if len(s)==1:
                z=(s[0],q[s[0]]//2)
                if z in roles and roles[z]!=bool(x):hit=False;break
                roles[z]=bool(x)
            else:
                row=[sum(k==8*i+q[i] for i in range(3)) for k in range(24)]
                if not x:
                    m0.append(row)
                    m0.append([sum(k==8*i+(q[i]^1) for i in range(3)) for k in range(24)])
                else:m1.append(row)
        if not hit:continue
        tt+=1
        rr=rank(m0) if m0 else 0
        if any((rank(m0+[x])==rr and rat_zero_forces(m0,x)) for x in m1):continue
        spans.append(dict(mask=mask,base_zero_linear=len(m0),base_nonzero=len(m1),single_gap=len(roles)))
    return dict(invariant=len(tr),nonzero=sum(bool(x) for x in Y),supports_before_phase=keep,regular_phase_survivors=survivors,tangent_before_linear=tt,tangent_linear_survivors=spans)

if __name__=='__main__':
 from scout_C1167_octonion_torus_signatures import split,signatures
 T,abc,nz,mat=split();_,sig=signatures(11,mat);out=[]
 for key,ww in sorted(sig.items()):
    z=scan(T,ww,11);out.append(dict(key=key,weight=ww,analytic=z)); print(key,'regular',z['supports_before_phase'],len(z['regular_phase_survivors']),'tangent',z['tangent_before_linear'],len(z['tangent_linear_survivors']),flush=True)
 Path('C-FMM-1169-ORDER11-TORUS-SUPPORT-SCOUT.json').write_text(json.dumps(out,indent=2)+'\n')
