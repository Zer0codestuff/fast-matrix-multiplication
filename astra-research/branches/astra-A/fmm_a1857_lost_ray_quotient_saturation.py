"""Exact Koszul and pair-space checks for the one-lost-ray substitutions."""
from fmm_a1856_triple_arbitrary_substitution_charge import *
from fmm_a1823_affine_near_block_koszul_robustness import arrange,rr
from fmm_a1831_saturated_koszul_image_pairspace import image_constraints
from fractions import Fraction as Q
import sympy as sp

def targets():
 S,I,E,V=frame()
 hits=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3) for i in hits[j]] for d in range(3)]
 P=[pivots(S[i][h] for i in I) for h in range(3)]
 for row in json.load(open('FMM-A1856-triple-arbitrary-substitution-charge-result.json')):
  J=row['E']
  for t in row['attempts']:
   if t['charges']!=[2,1] or t['lost'].count(0)!=2: continue
   h=t['c'];k=next(j for j in range(3) if t['lost'][j]);g=grp[k]
   r=dependencies([residue(S[i][h],P[h]) for i in J])[1]
   L=[]
   for rel in r:
    w={}
    for i,c in rel.items():m.add(w,S[J[i]][h],Q(c))
    if w:L.append(w)
   assert len(pivots(L))==1 and not residue(L[0],pivots(S[i][h] for i in g))
   w=L[0]
   P0=pivots([w])
   Fs=[[residue(x,P0) if j==h else x for j,x in enumerate(S[i])] for i in g]
   Fs=[F for F in Fs if all(F)]
   W,d=compact(tensor(Fs))
   # Use compact tensor with coordinate-sparse rank-one factors.
   R0=[]
   for i in range(3):
     env=list(pivots(F[i] for F in Fs).values())
     R0.append(env)
   GG=[[coordinate_target(R0[i],F[i]) for i in range(3)] for F in Fs]
   yield J,t,k,g,w,GG,W,d

def main():
 R=[]
 for J,t,k,g,w,GG,W,d in targets():
  s=commutator(W,d,10)
  D=[]
  for h in range(3):
   for r in (False,True):
    M,dd=arrange(GG,h,r);z=rr(M)
    H=image_constraints(M,dd)
    j=dd[0]*dd[2]-rr(H)
    T=H.nullspace()
    native=0;bad=0;other=[]
    for i,F in enumerate(GG):
     a,b=(h+1)%3,(h+2)%3
     if r:a,b=b,a
     v=sp.Matrix([F[h].get(s,0)*F[b].get(t,0) for t in range(dd[2]) for s in range(dd[0])])
     if H*v==sp.zeros(H.rows,1):native+=1
     else:bad+=1;other.append(i)
    dim=dd[0]-1;C=[]
    if z+dim>9*dim and z<=9*dim:
     for e in T:
      E=sp.Matrix(dd[2],dd[0],list(e))
      C.append(E.rank())
    D.append(dict(h=h,r=r,d=dd,wedge=z,div=dim,allowed=j,native=native,bad=bad,bad_ids=other,basis_ranks=C))
  print(J,'h',t['c'],'w',w,'d',d,'comm',s[0], 'Koszul',[(x['h'],x['r'],x['wedge'],x['div'],x['allowed'],x['native'],x['basis_ranks']) for x in D],flush=True)
  R.append(dict(E=J,c=t['c'],block=k,g=g,w={i:str(z)for i,z in w.items()},d=d,comm=s,koszul=D))
 with open('FMM-A1857-lost-ray-quotient-saturation-result.json','x') as out:json.dump(R,out,indent=2)
if __name__=='__main__':main()
