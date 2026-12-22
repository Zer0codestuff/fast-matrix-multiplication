"""Simultaneous eight exact rank-one pins produce an explicit affine residual with one row/column per nuisance.
Search fixed-submatrix rank obstructions, retaining the actual symbolic structure.
"""
from pathlib import Path
import itertools as it,json,collections as co,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply,ns,mat
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def cv(W):return sp.Matrix(W).applyfunc(sp.Rational)
def complete(P,N,V):
 A=sp.Matrix.hstack(*P)
 for v in V:
    if A.cols==N:break
    B=A.row_join(v)
    if B.rank()>A.cols:A=B
 assert A.shape==(N,N)and A.det()
 return A
def safe(X,affected):
 Z=[];T={};best=0
 for n in range(10,0,-1):
    if n<=best:break
    for I in it.combinations(range(10),n):
       P=[j for j in range(36)if not any((i,j)in affected for i in I)]
       if len(P)<=best:continue
       r=M([[Q(str(X[i,j]))for j in P]for i in I]).rank()
       if r>best:best=r;T=dict(rows=I,cols=P,rank=r)
    if best>=n:break
 return T
def main():
 D=json.loads(Path('FMM-A1738-new-10cubed-two-flag-clean-pins-result.json').read_text())
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 Z=[]
 for z in D:
    T,d=compact(tensor([S[i]for i in z['I']]))
    h=z['regular_axis'];L=z['left'];R=z['right'];hL=L[0]['h'];hR=R[0]['h']
    P=[cv(v['paired'][h])for v in L+R];A0=sp.Matrix.hstack(*P);assert A0.rank()==7
    H={}
    for S0,S1,a in [(R,L,hR),(L,R,hL)]:
       J=sp.Matrix.vstack(*(cv(v['functional']).T for v in S0))
       W=[cv(v['paired'][a])for v in S1]
       assert J.rank()==4 and all((J*w).is_zero_matrix for w in W)
       K=sp.Matrix.hstack(*W)
       for w in J.nullspace():
          if K.cols==6:break
          L0=K.row_join(w)
          if L0.rank()>K.cols:K=L0
       ix=list(J.rref()[1]);Y=sp.eye(10)[:,ix]*J[:,ix].inv()
       H[a]=K.row_join(Y).inv()[:6,:]
       T=apply(T,a,H[a])
    case=co.Counter();best={}
    for i in range(8):
       B=[v for j,v in enumerate(P)if j!=i]
       if sp.Matrix.hstack(*B).rank()!=7:continue
       J=complete(B,10,[sp.eye(10)[:,j]for j in range(10)]).inv()
       R0=apply(T,h,J);F=J*A0;E=sp.zeros(10,36);Aset=set();spans=[]
       for t,v in R0.items():E[t[h],6*t[hR]+t[hL]]=v
       for j in range(8):
          I=[r for r in range(10)if F[r,j]]
          assert max(I)<7
          cols=[6*j+k for k in range(6)]if j<4 else [6*k+j-4 for k in range(6)]
          spans.append(cols);Aset.update((r,k)for r,k in it.product(I,cols))
       M0=safe(E,Aset);case[M0['rank']]+=1
       if not best or M0['rank']>best['fixed']['rank']:
          best=dict(removed_basis_pin=i,T=mat(E),A=mat(F),variable_mask=sorted(Aset),paired_cols=spans,fixed=M0)
    print(z['I'][0],'pin relation',mat(sp.Matrix.hstack(*A0.nullspace())),'best fixed',best['fixed'],'cases',dict(case),flush=True)
    Z.append(dict(I=z['I'],h=h,h_left=hL,h_right=hR,rank5_target=True,**best))
 with Path('FMM-A1739-new-10cubed-eight-pin-completion-shape-result.json').open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
