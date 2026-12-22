#!/usr/bin/env python3
"""Certify a four-state recursion of exact rank-seven physical formulas."""
from pathlib import Path
src=Path('verify_D787_output_coordinate_witness.py').read_text().split('r=[]')[0]
exec(src)

def base(y,z):
    G=[g(y),g(z),g(y)]
    H=[inv(a) for a in G]
    return [tuple(mm(mm(G[j],M(tv[j])),H[(j+1)%3]) for j in range(3)) for tv in zip(U,V,C)]
def perm(a,p,q):
    return [[a[i^p][j^q] for j in range(2)] for i in range(2)]
def state(tt,k):
    a,b,c=tt
    return (perm(a,k&1,0),perm(b,0,k>>1),perm(c,k>>1,k&1))
def kron(a,b):
    return [[a[i//2][j//2]*b[i%2][j%2] for j in range(4)] for i in range(4)]
def brent(bank,n):
    fac=[tuple([v for row in m for v in row] for m in r) for r in bank]
    for ij,jk,ki in product(range(n*n),repeat=3):
        q=sum(a[ij]*b[jk]*c[ki] for a,b,c in fac)
        assert q==int(ij%n==jk//n and jk%n==ki//n and ki%n==ij//n)

F0=base(F(10,9),F(13,14))
shift=(0,2,3,1,0,1,2) # XOR on (C-row, C-column) in C's cyclic trace orientation
def weights(B,side):
    return [[abs(c0)*bounds_sqrt(sum(t*t for t in flat(a))*sum(t*t for t in flat(b)),10**15)[side] for c0 in flat(c)] for a,b,c in B]
W=weights(F0,1)
WL=weights(F0,0)
balanced=(tuple(sum(W[t][i^shift[t]] for t in range(7)) for i in range(4)),
          tuple(sum(WL[t][i^shift[t]] for t in range(7)) for i in range(4)))
m=F('4.476064')
assert max(balanced[0])<m
St=[[state(t,k) for t in F0] for k in range(4)]
for allf in St:brent(allf,2)
for k in range(4):
    depth2=[tuple(kron(x,y) for x,y in zip(pt,ct)) for t,pt in enumerate(St[k]) for ct in St[k^shift[t]]]
    brent(depth2,4)

def trans(j):
    tt=[[F(0) for _ in range(4)] for _ in range(4)]
    for x,t in product(range(4),range(7)):
        tt[x][x^shift[t]]+=W[t][j^x]
    assert all(sum(tt[x][y] for x in range(4))==balanced[0][j^y] for y in range(4))
    return tt
TT=[trans(j) for j in range(4)]
maxima=[]
row=[F(1),F(0),F(0),F(0)]
curr=[row]
for L in range(1,7):
    curr=[mm([r],M0)[0] for r in curr for M0 in TT]
    rmax=max(sum(r) for r in curr)
    assert rmax<4*m**L
    maxima.append(dict(depth=L,quadrant_words=len(curr),max_upper=float(rmax),norm_bound_upper=float(4*m**L)))
# Check the same objective for the historical Strassen two-orientation scheduling class.
BW=[]
for u,v,c in zip(U,V,C):
    sq=sum(a*a for a in u)*sum(a*a for a in v)
    a,b={2:(0,1),4:(2,0)}[sq]
    BW.append([(abs(x)*a,abs(x)*b) for x in c])
balanced_old=(0,0,1,1,0,1,1)
for j in range(4):
    ans=tuple(sum(BW[t][j^balanced_old[t]][i] for t in range(7)) for i in (0,1))
    assert ans==(2,2),(j,ans)

report=dict(y='10/9',z='13/14',shifts=shift,strict_mu_upper=str(m),
            exact_shifted_column_intervals=[[str(a),str(b)] for a,b in zip(balanced[1],balanced[0])],
            approximate=[float(x) for x in balanced[0]],
            plain_base_output_coordinate_values_approx=[float(sum(W[t][j] for t in range(7))) for j in range(4)],
            exact_Brent_states_depth1=4,exact_Brent_states_depth2=4,
            exact_Brent_equations=4*(64+4096), tested_depths=maxima,old_switches=balanced_old,
            old_exact_column_norm='2+2sqrt(2)')
Path('verify-D789-switched-frobenius-pressure.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
