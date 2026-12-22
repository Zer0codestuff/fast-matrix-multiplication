"""One fixed-pair affine perturbation cannot improve the near block by a norm estimate;
test exact unaltered minors and affine symbolic elimination instead."""
from pathlib import Path
import collections as co,itertools as it,json,time
from fractions import Fraction as Q
import sympy as sp
from flint import fmpq_mat
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1749_symbolic_koszul_after_clean_pins import elim
from fmm_a1769_independent_full_six_factor_pencils import modout
def decode(X):return {i:Q(q)for i,q in X}
def arrange(K,h,rev=False):
 a,b=(h+1)%3,(h+2)%3
 if rev:a,b=b,a
 d=[max(max(X[h])+1 for X in K),max(max(X[a])+1 for X in K),max(max(X[b])+1 for X in K)]
 Y=co.defaultdict(lambda:sp.Rational(0))
 for F in K:
    for (i,u),(j,v),(k,z) in it.product(F[h].items(),F[a].items(),F[b].items()):Y[i,j,k]+=u*v*z
 R={q:i for i,q in enumerate(it.combinations(range(d[0]),2))}
 M=sp.zeros(len(R)*d[2],d[0]*d[1])
 for (i,j,k),z in Y.items():
    for s in range(d[0]):
       if s!=i:M[R[tuple(sorted((i,s)))]*d[2]+k,s*d[1]+j]+=z*(1 if i<s else -1)
 return M,tuple(d)
def rr(V):
 if not V.rows or not V.cols:return 0
 return fmpq_mat([[str(z)for z in R]for R in V.tolist()]).rref()[1]
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for A in E:
    I=A['near'];axis=A['axes'];aa,b=[decode(A[x])for x in ('a','near_b')]
    P=[]
    for h in range(3):
       init=[aa,b][h]if h<2 else None
       U=list(pivots(S[i][axis[h]]for i in I).values())
       D=[init]if init else []
       for W in U:
          if residue(W,pivots(D)):D.append(W)
       assert len(D)==len(U);P.append(D)
    F=[]
    for i in I:F.append([coordinate_target(P[h],S[i][axis[h]])for h in range(3)])
    d=[len(W)for W in P];t=sp.symbols('v:'+str(d[2]))
    X=[*F,[{0:Q(1)},{0:Q(1)},dict(enumerate(t))]];O=[]
    for rev in (False,True):
       M,d0=arrange(X,2,rev);M0=M.subs(dict.fromkeys(t,0))
       ar=[i for i in range(M.rows)if all(not M[i,j].free_symbols for j in range(M.cols))]
       ac=[j for j in range(M.cols)if all(not M[i,j].free_symbols for i in range(M.rows))]
       a,b=rr(M[ar,:]),rr(M[:,ac]);u=rr(M0)
       cert=elim(M,28) if max(a,b)<28 and u>=28 else None
       print(A['exterior'],'reverse',rev,'shape',M.shape,'native',u,'rank without changed rows/cols',a,b,'cert',bool(cert),flush=True)
       O.append(dict(reverse=rev,matrix=M.shape,native=u,rowfree=a,colfree=b,const_elimination=cert))
    R.append(dict(E=A['exterior'],checks=O))
 with Path('FMM-A1823-affine-near-block-koszul-robustness-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
