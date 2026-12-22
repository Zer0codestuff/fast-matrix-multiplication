"""Compute exact invariant rank-six commutator flags in the six 10^3 cores."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def mat(A):return [[str(v)for v in r]for r in A.tolist()]
def main():
 P=json.loads(Path('FMM-A1735-new-10cubed-core-commutator-search-result.json').read_text())
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 R=[]
 for D in P:
    I=D['I'];T,d=compact(tensor([S[i]for i in I]));W=[]
    for z in D['axes']:
       h=z['h'];a,b=(h+1)%3,(h+2)%3;t=z['hit']
       A=[sp.Matrix(10,10,lambda i,j:sp.Rational(T.get(tuple(k if g==h else i if g==a else j for g in range(3)),0)))for k in range(10)]
       at=lambda f:sum((q*M for q,M in zip(f,A)),sp.zeros(10))
       F=at(t['ref']);assert F.det()
       B=[M*F.inv()for M in A];Tf,Tg=at(t['f'])*F.inv(),at(t['g'])*F.inv()
       X=Tf*Tg-Tg*Tf;assert X.rank()>=z['best']
       D0=[M*N-N*M for M,N in it.combinations(B,2)]
       L=sp.Matrix.hstack(*D0);K=sp.Matrix.vstack(*D0)
       r=L.rank();s=K.rank();E=sp.Matrix.hstack(*L.columnspace());J=sp.Matrix.hstack(*K.nullspace())
       W0=dict(h=h,comm_rank=X.rank(),span_comm=r,common_kernel=10-s,intersection=r+10-s-E.row_join(J).rank(),
            L=mat(E),K=mat(J),ref=t['ref'],pivots=[t['f'],t['g']])
       print(I[0],h,'rank',X.rank(),'span',r,'kernel',10-s,'intersection',W0['intersection'],flush=True)
       W.append(W0)
    R.append(dict(I=I,axes=W))
 with Path('FMM-A1737-new-10cubed-commutator-flag-geometry-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
