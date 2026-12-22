"""A1973. Rational frame recovery inside the exact A1972 affine loci."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1971_rest_paired_contact_projective import instances
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1237_portal_native_shears import add
from fractions import Fraction as Q

def patch_rows(M,t):
 H=[]
 for h,x in enumerate(t):
  other=[u for u in t if u!=x]
  E=[sp.expand(M.extract(I,J).det().subs(x,1))for I,J in it.product(it.combinations(range(M.rows),2),it.combinations(range(M.cols),2))]
  G=sp.groebner(E,*other)
  if list(G)==[1]:continue
  # Exact small rational search inside the solved loci, not claimed complete.
  for ans in sp.solve(list(G),other,dict=True):
   free=sorted(set(other)-set(ans),key=str)
   for v in it.product((0,1,-1,2,-2),repeat=len(free)):
    L=dict(zip(free,v));z=[sp.Integer(1)if j==h else sp.sympify(ans.get(w,w)).subs(L)for j,w in enumerate(t)]
    if not all(w.is_Rational for w in z):continue
    P=M.subs(dict(zip(t,z)));assert P.rank()==1
    if sp.Matrix(H+[z]).rank()>len(H):H.append(z)
    if len(H)==len(t):return H
 return H

def main():
 S,I,E,V=frame()
 Z=json.load(open('FMM-A1969-protected-nonzero-lift-frontier-result.json'))
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 D=json.load(open('FMM-A1972-rest-contact-affine-obstruction-result.json'))
 R=[]
 for x,d,(J,r,u,v,_)in zip(Z,D,instances()):
  c=x['axis'];a=(c+1)%3;b=(c+2)%3;order=(a,b,c)
  native=[[[S[i][h]for h in order]for i in H[j]]for j in (r,r+3)]
  soft=next(j for j in range(2)if all(not residue(w,pivots(g[h]for g in native[j]))for h,w in ((0,u),(1,v))))
  F=native[soft];B=[]
  for h,old in enumerate([u,v,None]):
   D0=[old]if old else []
   for z in pivots(x[h]for x in F).values():
    if residue(z,pivots(D0)):D0.append(z)
   B.append(D0)
  assert [len(z)for z in B]==[4,3,4]
  G=[[coordinate_target(B[h],z)for h,z in enumerate(x)]for x in F]
  t=sp.symbols('v:4');gb=list(map(sp.sympify,d['ideal']))
  t0=sp.symbols('t:4');out=[];tryct=0;best=0
  for pars in sorted(it.product((0,1,-1,2,-2),repeat=4),key=lambda v:(sum(map(abs,v)),v)):
   if any(z.subs(dict(zip(t,pars))) for z in gb):continue
   tryct+=1
   Q0=G+[[{0:Q(1)},{0:Q(1)},{i:Q(q)for i,q in enumerate(pars)if q}]]
   T=tensor(Q0)
   M=sp.Matrix(3,4,lambda i,j:sum(t0[k]*T.get((k,i,j),0)for k in range(4)))
   rows=patch_rows(M,t0);best=max(best,len(rows))
   if len(rows)<4:continue
   A=sp.Matrix(rows).inv()
   L=[]
   for j,w in enumerate(rows):
    Y=M.subs(dict(zip(t0,w)));i,l=next((i,k)for i,k in it.product(range(3),range(4))if Y[i,k])
    assert Y.rank()==1
    D0=[A[:,j],Y[:,l],Y[i,:]/Y[i,l]];P=[]
    for h,z0 in enumerate(D0):
     z={}
     for k,q in enumerate(z0):
      if q:add(z,B[h][k],Q(str(q)))
     P.append(z)
    L.append(P)
   zz={}
   for i,q in enumerate(pars):
    if q:add(zz,B[2][i],Q(q))
   assert tensor(L)==tensor(F+[[u,v,zz]])
   out.append(dict(parameter=pars,A_slices=[list(map(str,w))for w in rows],terms=[[[[i,str(q)]for i,q in f.items()]for f in v0]for v0 in L],
                   native_other=H[r+3*(1-soft)],pair=[[[i,str(q)]for i,q in w.items()]for w in (u,v,zz)],order=order))
   break
  print(J,'tried',tryct,'best',best,'witness',bool(out),out[0]['parameter']if out else None,flush=True)
  R.append(dict(I=J,host=r,tries=tryct,best=best,exact=out))
 with Path('FMM-A1973-rest-contact-constructive-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
