"""Simultaneous three-parameter localized paired-bank certificate."""
from pathlib import Path
import collections as co,json,itertools as it
from fmm_a1767_reciprocal_pair_module import rays,polycols,coefficient_rows,eliminate,report
from fmm_a1724_six_parameter_shared_contact_family import make
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fractions import Fraction as Q
from flint import fmpq_poly as FP
def grids():
 S,H=make();A=rays(S,H,[1]*3+[-1]*3,[Q(1)]*6)
 var={i:g['j']%3 for g in H for i in g['I']}
 for h in range(3):
    K=polycols(A,h);Z=co.defaultdict(list)
    for i,W in enumerate(K):Z[-1 if set(W)=={0} else var[i]].append((i,W))
    yield h,Z
def verify():
 out=[]
 for h,Z in grids():
    T=[]
    for j in range(3):
       # Erase every Taylor coefficient of the other two variable banks.
       B=[{0:U}for k,V in Z.items()if k!=j for i,K in V for U in K.values()]
       bb=pivots(R[0]for R in B)
       OO=[{0:U}for U in bb.values()]
       RR,N,n=coefficient_rows([*OO,*(W for i,W in Z[j])])
       D=eliminate(RR,N);p=FP([1])
       for a in D:p*=a
       fs,_=report(p);good=N==len(D) and all(f in ('t','t + 1')for f,k in fs)
       row=dict(bank=j,static_quotient=n,independent=len(D),dynamic=N,regular_everywhere=good,factors=fs)
       print(h,row,flush=True);T.append(row)
    out.append(dict(h=h,banks=T,pinned=len(Z[-1]),slots={k:[i for i,W in V]for k,V in Z.items()}))
 with Path('FMM-A1768-reciprocal-full-localized-pair-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':verify()
