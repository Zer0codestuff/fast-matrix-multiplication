"""A1960: isolate rank-nine counts in the independent A1957 frames."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1860_native_quadric_secant_rank_nine_screen import pairing
from fmm_a1861_independent_native_diagonal_replay import solve
from fmm_a1849_secant_four_completion_obstruction import basis

def frames():
 X=json.load(open('FMM-A1957-isolated-nine-C-factor-locus-result.json'))
 for j,x in enumerate(X['loci']):
  M=[sp.zeros(7,6)for i in range(4)];a=b=0
  for s in x['sectors']:
   for i,q,k,v in s['T']:M[k][a+i,b+q]=sp.Rational(v)
   a+=s['a'];b+=s['b']
  A,B,C,D=([M[0],M[2],M[3],M[1]+M[3]]if j==0 else [M[2],M[0]-M[2],M[1]+M[3],-M[1]])
  yield x['I'],(A,B,C,D)
def main():
 R=[]
 for J,(A,B,C,D)in frames():
  Z=pairing(A,B,C,D);x=sp.Matrix(sp.symbols('x:'+str(Z[0].cols)));y=sp.Matrix(sp.symbols('y:'+str(Z[0].rows)))
  w=[sp.expand((y.T*N*x)[0])for N in Z]
  print(J,'pairing',w,flush=True)
  W,a,b=basis(B,C,7);Y,c,d=basis(B.T,C.T,6)
  assert (a,b)==(c,d) and (a+b)==5 and (B+C).rank()==5
  P,Q=[W.inv()*X*Y.inv().T for X in (A,D)]
  G=[range(a),range(a,a+b)];res=[]
  blockAB=[P[5:,:].rank(),Q[5:,:].rank(),P[5:,:].row_join(Q[5:,:]).rank()]
  blockBA=[P[:,5:].rank(),Q[:,5:].rank(),P[:,5:].col_join(Q[:,5:]).rank()]
  print(J,'off-5 A',blockAB,'B',blockBA,flush=True)
  for mode in ('four','A6-extra0','A6-extra1','B6-extra0','B6-extra1'):
   rank=4 if mode=='four' else 3
   if mode=='four':mask=set(it.product(G[0],G[0]))|set(it.product(G[1],G[1]))
   else:
    g=int(mode[-1]);mask=set(it.product(G[1-g],G[1-g]))
    mask|=set(it.product(range(7),G[g]))if mode[0]=='A'else set(it.product(G[g],range(6)))
   X,Y=P.copy(),Q.copy()
   for k,l in mask:X[k,l]=sp.Symbol('x%d_%d'%(k,l));Y[k,l]=sp.Symbol('y%d_%d'%(k,l))
   good,trace=solve(X,Y,rank)
   print(J,mode,good,trace,flush=True)
   res.append(dict(mode=mode,inconsistent=good,trace=trace))
  R.append(dict(I=J,pairing=list(map(str,w)),normalized=[[[str(v)for v in r]for r in H.tolist()]for H in (P,Q)],sizes=[a,b],masked=res,off5A=blockAB,off5B=blockBA))
 with Path('FMM-A1960-isolated-nine-secants-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
