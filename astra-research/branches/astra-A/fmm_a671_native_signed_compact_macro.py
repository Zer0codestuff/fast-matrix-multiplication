"""Recognize the same native 15 factors in the exact unimodular compact lift and put all four blocks in that gauge."""
import json,itertools,collections
from pathlib import Path
import sympy as sp
from fmm_a653_native_eight_independent_aggregate import matched
from fmm_a507_integer_macro_linear_lift_independent import expand

A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open(A['base']));Q=json.load(open(A['source']))
P=[sp.Matrix([[sp.Rational(x)for x in q]for q in row]).T for row in A['global_lift']]
slots=Q['cores'][3]['slots'];U=P[0][:,18:24];V=sum([P[1][:,9*i:9*i+9]for i in range(3)],sp.zeros(63,9));W=P[2][:,18:24]
R=[];minors=[]
for L,k in zip([U,V,W],'wvu'):
 I=list((L.T).rref()[1]);B=sp.Matrix([O[k][i]for i in slots]).T
 A0=L[I,:];C=A0.inv()*B[I,:];assert L*C==B
 assert abs(A0.det())==1 and all(x.denominator==1 and abs(x)<=1 for x in C)
 R.append([list(map(int,C[:,i]))for i in range(C.cols)])
 minors.append(dict(pivots=I,det=int(A0.det())))
M=list(zip(*R))
Z=[tuple(sum((x&1)<<j for j,x in enumerate(v))for v in t)for t in M]
assert matched(Z,Q['cores'][3]['canonical_slots'],list(range(15)))
# A direct 216-factor coefficient check in the compact local model.
truth=dict((((2*i+k,3*i+j,2*j+k),1)for i,j,k in itertools.product(range(3),range(3),range(2))))
actual=expand(M);assert actual==truth
# Replicate the same 15-factor solution in all four copies of the validated compact integer macro.
S=[]
for q in range(4):
 for u,v,w in M:
  a=[0]*24;a[6*q:6*q+6]=u
  b=[0]*27
  if q<3:b[9*q:9*q+9]=v
  else:b=v*3
  c=[0]*24;c[6*q:6*q+6]=w
  S.append((a,b,c))
F=expand(S)
target=collections.Counter()
for q in range(4):
 for (a,b,c),z in truth.items():
  for l in ([q]if q<3 else [0,1,2]):target[a+6*q,b+9*l,c+6*q]+=z
assert F==target
with open('FMM-A671-native-signed-15-and-aligned-60-compact-exact.json','x')as f:
 json.dump(dict(local=M,aligned=S,unimodular_minors=minors,mod2_slot_equivalence=True,local_support=len(truth),aligned_support=len(F)),f,indent=2);f.write('\n')
print('compact 15 / aligned60 exact',len(truth),len(F))
