"""A2052: unit exact all-field certificates for no ordinary-flip reduction.
For the new A2031 strict153 tape, incl. pair-span envelopes.
"""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from flint import fmpz_mat as M

def sparse_unit(columns):
 P={};cert=[];I=[]
 for v,V in enumerate(columns):
  w={k:int(z)for k,z in V.items()if z}
  assert all(w[k]==z for k,z in V.items())
  for j,u in P.items():
   t=w.pop(j,0)
   if t:
    for k,z in u.items():
     if k==j:continue
     y=w.get(k,0)-t*z
     if y:w[k]=y
     else:w.pop(k,None)
  if not w:continue
  j=min((k for k,z in w.items()if abs(z)==1),default=None)
  if j is None:return None,None
  x=w[j];P[j]={k:x*z for k,z in w.items()};I.append(v);cert.append([j,x])
 return I,cert

def snf_unit(columns,d):
 Z=M([[int(v.get(j,0))for v in columns]for j in range(d)]).snf()
 diag=[int(Z[i,i])for i in range(min(Z.nrows(),Z.ncols()))]
 assert all(z in (0,1,-1)for z in diag)
 return sum(bool(z)for z in diag)

def wedge(T,h):
 D=[{}for _ in range(9)]
 a,b=(h+1)%3,(h+2)%3;idx={z:i for i,z in enumerate(combinations(range(3),2))}
 for (x,y,z),q in T.items():
  F=(x,y,z)
  for j in range(3):
   i=F[h]
   if i==j:continue
   r=idx[tuple(sorted((i,j)))]*3+F[b]
   k=3*j+F[a]
   D[k][r]=q*(-1 if j>i else 1)
 return D

def main():
 W=json.load(open('FMM-A2051-KW-nonuniform-all-flip-packets-result.json'))
 p,F=next(load());Z=next(r for r in W if r['p']==p);P=Z['packets'];H=[]
 for G in P:
  J=[]
  for h in range(3):
   V=[F[i][h]for i in G];A,s=sparse_unit(V);assert A is not None
   B=[V[t]for t in A];assert all(not residue(w,pivots(B))for w in V)
   J.append(dict(source=A,pivots=s,B=B))
  T,d=compact(tensor([F[i]for i in G]));r=len(G);q=[]
  if max(d)>=r:
   assert max(len(X['B'])for X in J)==r
   # Direct physical coefficients of tensor as a matrix along suitable
   # mode, not only raw factor rank.
   for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    D=[{}for _ in range(d[h])]
    for t,z in T.items():D[t[h]][d[b]*t[a]+t[b]]=z
    U,s=sparse_unit(D)
    if U is not None and len(U)==r:q=['flatten',h,U,s];break
  elif r==4:
   assert d==(3,3,3)
   for h in range(3):
    D=wedge(T,h);I,s=sparse_unit(D)
    if I is not None and len(I)>=7:q=['wedge',h,I,s];break
    if I is None and snf_unit(D,9)>=7:q=['wedge Smith',h];break
  assert q
  H.append(dict(G=G,axes=J,local=q))
 allpairs=0
 for i,j in combinations(range(len(P)),2):
  for h in range(3):
   V=H[i]['axes'][h]['B']+H[j]['axes'][h]['B']
   J,s=sparse_unit(V)
   assert J is not None and len(J)==len(V)
   allpairs+=1
 R=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3
  D=[{36*i+j:u*v for i,u in x.items()for j,v in y.items()}for G in H for x,y in product(G['axes'][a]['B'],G['axes'][b]['B'])]
  J,s=sparse_unit(D);m=len(D)
  if J is None:r=snf_unit(D,1296);mode='Smith unit'
  else:r=len(J);mode='unit pivots'
  R.append(dict(axis=h,cols=m,unit_rank=r,method=mode,pivots=s));print(R[-1]['axis'],m,r,mode,flush=True)
 O=dict(source=p,packets=P,unit_pairwise_marginal_certificates=allpairs,local=[x['local']for x in H],
        bases=[[[x['source'],x['pivots']]for x in v['axes']]for v in H],envelopes=R)
 with Path('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
