"""A1971. Analyze the genuinely required rest-bank contact in A1969.
Rank10 of the pinned lost-line quotient would exclude it in all minimum banks."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fractions import Fraction
from fmm_a1970_four_anchor_affine_host_lift import data
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1955_four_anchor_quotient_pressure import combine
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1846_exceptional_near_isomorphism_census import iso
from fmm_a1834_exceptional_near_c_factor_forced_rank_drop_loci import compactAB
from fmm_a1961_isolated_nine_independent_replay import equations

def instances():
 S,I,E,V=frame()
 Z=json.load(open('FMM-A1969-protected-nonzero-lift-frontier-result.json'))
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 G=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 for x,(J,b,w,G0,B)in zip(Z,data()):
  c=x['axis'];a=(c+1)%3;d=(c+2)%3;k=x['host']
  F=[[S[i][h]for i in J]for h in range(3)]
  L=[dependencies([residue(u,P[h])for u in F[h]])[1]for h in (a,d)]
  U=next(e for e in L[0]if set(e)=={0,1,3});V0=next(e for e in L[1]if set(e)=={0})
  assert U[0] and V0[0]
  K0=[{i:Fraction(q)/Fraction(U[0])for i,q in U.items()},{i:Fraction(q)/Fraction(V0[0])for i,q in V0.items()}]
  u=combine(F[a],K0[0]);v=combine(F[d],K0[1])
  r=next(j for j in range(3)if not residue(u,pivots(S[i][a]for i in G[j])) and not residue(v,pivots(S[i][d]for i in G[j])));assert r!=k
  # The A-native short terms satisfy u3 = -u1 because in protected B relation
  # the surviving two products have opposite C coefficients and same fixed side.
  W0=dependencies([residue(q,P[c])for q in F[c]])[1]
  assert len(W0)==1 and set(W0[0])=={1,3}
  p=pivots([u]);C=list(pivots(S[i][c]for i in G[r]).values())
  Q=[[ [residue(S[i][a],p),S[i][d],coordinate_target(C,S[i][c])]for i in H[j]]for j in (r,r+3)]
  yield J,r,u,v,Q

def main():
 P=list(instances());N=[compact(tensor([f for T in item[-1]for f in T if all(f)]))[0]for item in P];R=[];EQ=[]
 for j,it0 in enumerate(P):
  t=0 if j<3 else 3;F=iso(N[j],N[t],(7,6,4));assert F
  X={tuple(F['permutations'][g][u[g]]for g in range(3)):z*sp.prod(F['signs'][g][F['permutations'][g][u[g]]]for g in range(3))for u,z in N[j].items()};assert X==N[t]
  EQ.append(dict(I=it0[0],host=it0[1],ray=[[i,str(v)]for i,v in sorted(it0[2].items())],signiso=F))
 for j in (0,3):
  it0=P[j];J=it0[0];U=it0[-1];rec=[]
  for T,a,b in [compactAB(f)for f in U]:
   assert a in (3,4) and b==3
   H=[sp.Matrix(b,a,lambda j,i:sp.Rational(T.get((i,j,h),0)))for h in range(4)]
   t=sp.symbols('p q r');charts=[]
   for pivot in range(4):
    v=iter(t);C=[1 if k==pivot else next(v)for k in range(4)]
    A,B,D=[H[k]-C[k]*H[pivot]for k in range(4)if k!=pivot];O=sp.zeros(b,a)
    F=(-B).row_join(A).row_join(O).col_join((-D).row_join(O).row_join(A)).col_join(O.row_join(-D).row_join(B))
    E,P0=equations(F,7 if a==3 else 8)
    G=sp.groebner(E,*t)
    charts.append(dict(pivot=pivot,ideal=list(map(str,G)),const=P0))
    print(J,a,pivot,'ideal',list(G),flush=True)
   rec.append(dict(a=a,b=b,locus=charts,T=[[i,j,k,str(x)]for (i,j,k),x in sorted(T.items())]))
  R.append(dict(I=J,sectors=rec))
 with Path('FMM-A1971-rest-paired-contact-projective-result.json').open('x')as file:json.dump(dict(equivalence=EQ,loci=R),file,indent=2)
if __name__=='__main__':main()
