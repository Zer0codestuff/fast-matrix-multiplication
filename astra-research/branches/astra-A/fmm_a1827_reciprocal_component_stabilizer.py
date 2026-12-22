"""Find the exact Lie algebra of subtotal stabilizers and motion at physical ports."""
from pathlib import Path
import collections as co,itertools as it,time,json
from fractions import Fraction as Q
import sympy as sp
from flint import fmpq as QF,fmpq_mat
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
def compact_terms(S,I,ax):
 B=[list(pivots(S[i][h]for i in I).values())for h in ax]
 return [[coordinate_target(B[j],S[i][h])for j,h in enumerate(ax)]for i in I],B
def lie(P,d):
 Q=co.defaultdict(dict);Cols=[(h,i,j)for h,n in enumerate(d)for i,j in it.product(range(n),repeat=2)]
 for k,(h,i,j)in enumerate(Cols):
    for t,v in P.items():
       if t[h]==j:
          R=t[:h]+(i,)+t[h+1:];Q[R][k]=v
 A=fmpq_mat([[str(W.get(j,0))for j in range(len(Cols))]for W in Q.values()]);M,r=A.rref();d0=M.tolist()[:r]
 P=[next(j for j,v in enumerate(R)if v)for R in d0];S=[]
 for j in sorted(set(range(len(Cols)))-set(P)):
    T={Cols[j]:QF(1)}
    for k,W in zip(P,d0):
       if W[j]:T[Cols[k]]=-W[j]
    S.append(T)
 return S
def motion(U,K,h):
 C=[{i:v for (a,i,j),z in T.items()if a==h and (v:=sum(W*U.get(q,0)for (b,p,q),W in T.items()if b==h and p==i))}for T in K]
 q=len(pivots([U,*C]))-1
 return q
def dec(X):return {j:Q(q)for j,q in X}
def main():
 S,_,_,_=frame();H=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for A in H:
    ax=A['axes'];O=[]
    for kind in ('near','far'):
       I=A[kind];F,B=compact_terms(S,I,ax);d=list(map(len,B));T=tensor(F);K=lie(T,d)
       K=[{W:Q(str(v))for W,v in X.items()}for X in K]
       T0=[[motion(W,K,h)for h,W in enumerate(F0)]for F0 in F]
       Q0=[]
       if kind=='near':
          for h,q in ((0,'a'),(1,'near_b'),(1,'b1'),(2,'c')):
             U=coordinate_target(B[h],dec(A[q]));assert U is not None
             Q0.append([q,motion(U,K,h)])
       else:
          U=coordinate_target(B[1],dec(A['far_b']));Q0.append(['far_b',motion(U,K,1)])
       print(A['exterior'],kind,d,'stabdim',len(K),'term motion',T0,'ports',Q0,flush=True)
       O.append(dict(kind=kind,shape=d,stabdim=len(K),motion=T0,ports=Q0,
          generators=[[[*k,str(z)]for k,z in W.items()]for W in K],bases=[[[[i,str(q)]for i,q in W.items()]for W in V]for V in B]))
    R.append(dict(E=A['exterior'],components=O))
 with Path('FMM-A1827-reciprocal-component-stabilizer-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
