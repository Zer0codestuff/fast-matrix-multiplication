"""Recompute the finite algebraic certificates that force three genuine outside dyads."""
import json
from pathlib import Path
import sympy as sp
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank']
E=json.load(open('FMM-A1139-near-affine-transverse-flats-1.json'))
R=json.load(open('FMM-A1142-two-slope-cover-complete.json'))
V=json.load(open('FMM-A1131-independent-all-one-outside-repair-obstruction.json'))
W=json.load(open('FMM-A1140-independent-rank-two-spare-direction-obstruction.json'))
assert E['full_coverage'] and len(E['candidates'])==len(R)==303
assert V['verified'] and W['verified']
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def coeff(a,b,p,q,i,j,k,l):
    M,N=p*a*q.T,p*b*q.T
    return sp.Matrix(1,3,[M[i,k]*M[j,l]-M[i,l]*M[j,k],
            M[i,k]*N[j,l]+N[i,k]*M[j,l]-M[i,l]*N[j,k]-N[i,l]*M[j,k],
            N[i,k]*N[j,l]-N[i,l]*N[j,k]])
d0,d1=map(len,B[0]);Q,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
counts={}
for i,z in enumerate(R):
    assert i==z['index'];e=E['candidates'][i];J=e['bank_indices'];assert e['rank']==18 and J==z['bank_indices']
    X=Q[:,J];assert X.rank()==18 and X.row_join(Y).rank()==20
    a,b=map(read,(e['missing_slice'],e['second_missing_slice']))
    U=st([sp.Matrix(B[j][0])for j in J],d0);W=st([sp.Matrix(B[j][1])for j in J],d1)
    H=st([(U[:,j]*W[:,j].T).reshape(d0*d1,1)for j in range(len(J))],d0*d1)
    assert H.row_join(a.reshape(d0*d1,1)).row_join(b.reshape(d0*d1,1)).rank()==20
    rows=[]
    for p in z['witness_rows']:
        M,N=map(read,(p['left'],p['right']));I=p['split_A_bank_indices']
        L=[j for j in range(len(J))if J[j] in I];K=[j for j in range(len(J))if J[j]not in I]
        assert not any(M*U[:,L]) and not any(N*W[:,K])
        q=coeff(a,b,M,N,*p['minor']);assert q==read(p['quadratic'])and any(q);rows.append(q)
    if z['proof']=='rank-two-binary-minors':assert len(rows)==2 and sp.Matrix.vstack(*rows).rank()==2
    else:
        assert z['proof']=='one-root-double-binary-minor' and len(rows)==1
        q=rows[0];assert q[1]**2==4*q[0]*q[2]
    counts[z['proof']]=counts.get(z['proof'],0)+1
    if i%50==0:print('checked',i,counts,flush=True)
d=dict(helpers=Z['helpers'],field='Q and C',side=1,bank_dyads=43,target_terms=20,minimum_outside_dyads=3,
       bank_quotient_rank=10,maximal_paid_quotient_rank=7,paid_atom_closures=E['total_modular_closures'],
       rank19_one_outside_branches=29,rank18_one_missing_slice_branches=2,rank18_two_missing_slice_branches=len(R),
       proof_types=counts,verified=True)
with Path('FMM-A1143-independent-all-two-outside-cover.json').open('x')as file:json.dump(d,file,indent=2);file.write(chr(10))
print(d,flush=True)
