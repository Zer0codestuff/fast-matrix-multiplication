"""Exact degree-(2,2) membership certificates for gap 2/3 when both sides have direct obstructions."""
from pathlib import Path
from itertools import product, combinations, combinations_with_replacement
from math import lcm
import argparse,json
from flint import fmpz_mat,fmpq_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
H=Path('fmm_Ballard_ten_full_koszul_envelope_audit.py').read_text();exec(H[H.index('F,U=seed()'):H.index('def compute(')])
P=argparse.ArgumentParser();P.add_argument('--source',required=True);P.add_argument('--out',required=True);P.add_argument('--only',default='*');a=P.parse_args()

def canonical_null_rows(F):
 R,r=fmpq_mat(F.transpose()).rref(); pp=[next(j for j in range(R.ncols()) if R[i,j]) for i in range(r)];J=sorted(set(range(R.ncols()))-set(pp));ans=[]
 for j in J:
    rw=[0]*R.ncols();rw[j]=1
    for i,k in enumerate(pp):rw[k]=-R[i,j]
    h=lcm(*(int(z.denominator) if hasattr(z,'denominator') else 1 for z in rw));ans.append([int(h*z) for z in rw])
 return ans

def side(z,q,W,T,F,D,ni,nj,flip):
 A,B,C=W;d,b,c=map(len,W)
 if flip:F=F.transpose();D=[(j,i,l,s) for i,j,l,s in D];ni,nj=nj,ni;b,c=c,b;B,C=C,B;T=[list(zip(*s)) for s in T]
 N=canonical_null_rows(F);nr=len(N);E=[[[0]*(d*c) for _ in range(nr)] for _ in range(ni)]
 for i,j,l,s in D:
  for v in range(nr):
   for u in range(c):E[i][v][l*c+u]=s*N[v][j*c+u]
 ij=list(product(combinations_with_replacement(range(d),2),combinations_with_replacement(range(c),2)))
 terms=[]
 for (i,j),(k,l) in ij:
  Q=[]
  for x,y in set(((i,j),(j,i))):
   for z0,w in set(((k,l),(l,k))):Q.append((x*c+z0,y*c+w))
  terms.append(Q)
 ans=[]
 for r,s,i,j in q['minors']:
  A0,B0,C0,D0=E[i][r],E[j][s],E[i][s],E[j][r]
  ans.append([sum(A0[a]*B0[b]-C0[a]*D0[b] for a,b in Q) for Q in terms])
 x=q['direction'];y=[sum(x[a]*x[b] for a,b in Q) for Q in terms]
 G=fmpz_mat(ans);n=G.nrows(); piv=q['monomial_pivots'];assert len(piv)==n
 C=fmpz_mat([[G[i,j] for i in range(n)] for j in piv]);V=fmpz_mat([[y[j]] for j in piv]);coef=C.solve(V)
 qexact=G.transpose()*coef
 assert all(qexact[i,0]==v for i,v in enumerate(y))
 D0=[[T[i][j][k] for j in range(b)] for i,k in product(range(d),range(c))];v=[sum(u*rw[j] for u,rw in zip(x,D0)) for j in range(b)]
 assert any(v)
 return dict(proof=True,side='R' if flip else 'L',minors=n,coefficients_nonzero=sum(bool(z) for z in coef.entries()),flatten_gap=v)
O={}
for ix,z in json.loads(Path(a.source).read_text()).items():
 if a.only!='*' and ix not in a.only.split(','):continue
 if not all(q['direct'] for q in z['sides']):continue
 W,T,F,D,ni,nj=rebuild(z);r=F.rank();t=z['target'];assert r>=z['rank']
 if r>t:
    out=dict(ids=z['ids'],rank=r,target=t,proof=True,type='koszul')
 else:
    assert t-r<=3
    out=dict(ids=z['ids'],rank=r,target=t,proof=True,type='degree-(2,2) squared escape',sides=[side(z,q,W,T,F,D,ni,nj,f) for f,q in zip((False,True),z['sides'])])
 O[ix]=out;print(ix,out,flush=True);Path(a.out).write_text(json.dumps(O,indent=2))
