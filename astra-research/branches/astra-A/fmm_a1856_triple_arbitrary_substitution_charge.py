"""Charge two affine substitutions and one surviving exterior rank, then kill all
three outside slots on the third mode by a protected rank-tight core quotient."""
from pathlib import Path
import itertools as it,json,collections as co
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,koszul,commutator
from fmm_a1846_exceptional_near_isomorphism_census import iso
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
def span(V):return list(pivots(V).values())
def support_of(Y,U):
 T=coordinate_target(sum(U,[]),Y);assert T is not None
 K={i:(j,W)for j,X in enumerate(U)for i,W in zip(range(sum(map(len,U[:j])),sum(map(len,U[:j+1]))),X)}
 R=[{}for _ in U]
 for i,q in T.items():
    j,W=K[i];m.add(R[j],W,q)
 return R
def min_charge(S,J,P,a,b,c):
 V=[residue(S[i][a],P[a])for i in J]
 K=dependencies(V)[1];d=len(span(V))
 W=[residue(S[i][b],P[b])for i in J]
 Z=[S[i][c]for i in J]
 if not K:return d,0
 if len(K)==1:
    z=K[0];Y={}
    for i,q in z.items():m.add(Y,S[J[i]][a],q)
    if not Y:return d,0
    M=[outer(x,y)for x,y in zip(W,Z)]
    _,F=dependencies(M)
    if all(not sum(v*q.get(i,0)for i,v in z.items())for q in F):
       q0=1
    else:q0=0
    # If C_i independent, alpha_i must leave a nonzero on some index
    # in the mandatory A relation. Check B-rank of all possible supports.
    if len(span(Z))==len(J):
       lower=min(len(span(W[i]for i in I))for r in range(1,len(J)+1)
         for I in it.combinations(range(len(J)),r)if set(I)&set(z))
       q0=max(lower,q0)
    return d,q0
 return d,0
def bound(X,c,D,Known):
 Q=pivots(D)
 if not Q:return dict(lb=10,d=None,kind='unchanged')
 F=[[residue(U,Q)if h==c else U for h,U in enumerate(V)]for V in X]
 T,d=compact(tensor([U for U in F if all(U)]));d0=len(Q)
 B=(max(d),None);K=[]
 for h in range(3):
    for p in (1,2,3):
       if d[h]<=p:continue
       r,n=koszul(T,d,h,p);K.append([h,p,r,n])
       if r>B[0]:B=(r,[h,p,n])
 if sorted(d)==[4,6,7]:
    ax=[d.index(i)for i in (7,6,4)]
    T0={tuple(X[h]for h in ax):q for X,q in T.items()}
    for j,N in enumerate(Known):
       g=iso(T0,N,(7,6,4))
       if g:return dict(lb=10,d=d,kind='known exact quotient rank10',representative=j,map=g)
 return dict(lb=B[0],d=d,kind='Koszul',wedge=B[1])
def main():
 S,I,E,V=frame()
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 F=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text())
 Know=[]
 for j in (0,3):
    U,V=get(F[j],S);M,d=compact(tensor([X for X in U+V if all(X)]));assert d==(7,6,4);Know.append(M)
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 G=[[span(S[i][h]for i in J)for J in grp]for h in range(3)]
 D0=json.loads(Path('FMM-A1814-triple-anchor-localization-result.json').read_text())
 R=[]
 for X in D0:
    if len(X['groups'])!=1:continue
    J=X['E'];O=[]
    for c in range(3):
       _,K=dependencies([residue(S[i][c],P[c])for i in J])
       C=[]
       for q in K:
          Y={}
          for i,z in q.items():m.add(Y,S[J[i]][c],z)
          if Y:C.append(Y)
       W=[[]for _ in range(3)]
       for Y in C:
          for k,z in enumerate(support_of(Y,G[c])):
             if z:W[k].append(z)
       L=[bound([S[i]for i in J0],c,D,Know)for J0,D in zip(grp,W)]
       guaranteed=sum(j['lb'] for j in L if j['lb']==10 or (j['d']and j['lb']<=max(j['d'])+2))
       # All projections made into their own blocks. For any one summand
       # not satisfying the optimum additivity condition, keep it last;
       # in this observed scope all unaffected terms satisfy it.
       if any(D and q['lb']<10 for D,q in zip(W,L)):guaranteed=None
       for a,b in [((c+1)%3,(c+2)%3),((c+2)%3,(c+1)%3)]:
          x,y=min_charge(S,J,P,a,b,c)
          O.append(dict(a=a,b=b,c=c,charges=[x,y],lost=[len(span(z))for z in W],blocks=L,full_core=guaranteed,proved=guaranteed is not None and x+y+guaranteed>=33))
    print(J,'best',[(w['charges'],w['lost'],[v['lb']for v in w['blocks']])for w in O],'wins',sum(w['proved']for w in O),flush=True)
    R.append(dict(E=J,attempts=O))
 with Path('FMM-A1856-triple-arbitrary-substitution-charge-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
