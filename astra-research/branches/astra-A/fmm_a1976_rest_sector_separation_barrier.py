"""A1976: certify that none of the six forced rest-bank contacts can be
handled by separate factorizations of its two original sectors."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1971_rest_paired_contact_projective import instances
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,koszul
from fmm_a1823_affine_near_block_koszul_robustness import arrange,rr

def confines(M,x):
 Q=[sp.expand(M.extract(I,J).det())for I,J in it.product(it.combinations(range(M.rows),2),it.combinations(range(M.cols),2))]
 G=[sp.groebner([q.subs(z,1)for q in Q],*(w for w in x if w!=z))for z in x]
 for v in it.product((0,1,-1),repeat=len(x)):
  if next((a for a in v if a),0)!=1:continue
  l=sum(a*b for a,b in zip(v,x));test=[]
  for t,g in zip(x,G):
   q=l.subs(t,1)
   p=next((k for k in range(1,5)if not g.reduce(sp.expand(q**k))[1]),None)
   if p is None:break
   test.append(p)
  if len(test)==len(x):return [v,test]
 return None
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
   R0=[old]if old else []
   for z in pivots(x[h]for x in F).values():
    if residue(z,pivots(R0)):R0.append(z)
   B.append(R0)
  assert [len(z)for z in B]==[4,3,4]
  G=[[coordinate_target(B[h],z)for h,z in enumerate(x)]for x in F]
  x0=sp.symbols('x:4');T=tensor(G)
  M=sp.Matrix(3,4,lambda i,j:sum(x0[k]*T.get((k,i,j),0)for k in range(4)))
  N=M[1:,:]
  L=confines(N,x0);assert L
  C=sp.Matrix([list(N.diff(z))for z in x0]).T
  K=C.nullspace();assert len(K)==1 and K[0]==sp.eye(4)[:,0]
  gamma=[-M[0,j].diff(x0[0])for j in range(4)]
  p=sp.symbols('v:4');Y=sp.Matrix(3,4,lambda i,j:M[i,j]+(x0[0]*gamma[j]if i==0 else 0))
  witness=next((q for q in map(sp.sympify,d['ideal'])if q.subs(dict(zip(p,gamma)))),None)
  spec=None
  if witness is None:
   assert all(Y[0,j].diff(x0[0])==0 for j in range(4))
   C0=[Y.diff(z)for z in x0[1:]]
   Tv=[sp.Matrix([list(P[:,j])for P in C0]).T for j in range(4)]
   assert sp.Matrix([list(W)for W in Tv]).rank()==4
   Dp=sum((u*V for u,V in zip(x0,Tv)),sp.zeros(3,3))
   spec=confines(Dp,x0);assert spec
  other,d0=compact(tensor(native[1-soft]))
  k=[koszul(other,d0,h,1)[0]for h in range(3)];assert max(k)==5
  cert=dict(I=J,host=r,soft=soft,A_slice_confinement=L,only_drop_gamma=list(map(str,gamma)),wedge_conflict=str(witness)if witness else None,C_slice_confinement_at_exception=spec,stiff_exact_rank=5)
  print(cert,flush=True);R.append(cert)
 with Path('FMM-A1976-rest-sector-separation-barrier-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
