import json,sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1859_single_off_quadric_exact_certificate import matrix0
S,*_=frame()
V=json.load(open('FMM-A1859-native-quadric-secant-exact-certificate-result.json'));R=[]
for X in V:
 J=X['E'];a,b,c=X['axes']
 B=matrix0([S[i][b]for i in J]);C=matrix0([S[i][c]for i in J])
 # C columns even independent by themselves and B columns nonzero.
 assert C.rank()==3 and all(any(B[:,i]) for i in range(3))
 H=sp.Matrix.hstack(*[sp.kronecker_product(B[:,i],C[:,i]) for i in range(3)])
 assert H.rank()==3
 R.append(dict(E=J,physical_pair_rank=3))
with open('FMM-A1862-physical-first-marginal-replay-result.json','x')as fp:json.dump(R,fp,indent=2)
