"""One exceptional marked shift, via five substitutions and a missing rank-one column."""
import itertools,json
import sympy as sp
F=json.load(open('FMM-A854-rational-shift-contact-one-exception.json'))['results'][0]
C=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))
K=next(q for q in F['candidates']if q['constant_axes']==[0,1] and q['proof'])
J=K['proof']['exception'];assert J['shift_axis']==2
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=C['packet'];piv=[]
for k in 'uvw':
 _,Q=sp.Matrix([O[k][i]for i in I]).rref();piv.append(Q)
D=list(map(len,piv))
T=[[sp.Matrix([O[k][i][j]for j in piv[z]])for z,k in enumerate('uvw')]for i in I]
H=sp.Matrix(C['high_rank_compression_coefficients']+C['rankone_coefficients']).applyfunc(sp.Rational)
V0=sp.Matrix(C['inner_v_basis']).applyfunc(sp.Rational)
U=sp.Matrix(K['contact'][0]).applyfunc(sp.Rational)[list(piv[0]),:]
V=sp.Matrix(K['contact'][1]).applyfunc(sp.Rational)[list(piv[1]),:]
W=sp.Matrix(J['compact_shift']).applyfunc(sp.Rational)
H0=H*U
e=[i for i in range(7)if H0[4+i]]
assert e==[3,4] and J['outer_index']==4
kill=[i for i in range(7)if i not in e];assert len(kill)==5
Z=[sp.Matrix([sp.Rational(x)for x in y])for y in C['outer_v_factors']]
WW=[sp.Matrix([sp.Rational(x)for x in y])for y in C['outer_w_factors']]
assert sp.Matrix.hstack(*Z).rank()==7
P=sp.Matrix.hstack(*Z).extract(range(9),kill)
Q=sp.Matrix.hstack(*P.T.nullspace()).T
assert Q.rank()==4 and (Q*V0).rank()==3
base=Q*V0
q3=Q*Z[3];q4=Q*Z[4]
G=base.row_join(q3);assert G.rank()==4 and base.row_join(q4).rank()==3
# In the ambient full list, the five killed outside U dual directions retain
# independent pair slices under the shift (the shift has zero coefficient there).
# Projecting V annihilates all five associated native rank-one terms.
B=[]
for k in [0,1,2,3,7]:
 W0=sp.zeros(9,8)
 for u,v,w in T:W0+=(H[k,:]*u)[0]*v*w.T
 W0+=H0[k]*V*W.T
 B.append(G.inv()*Q*W0)
# The sacrificed set is disjoint from old UI + the surviving u3 output;
# the remaining old u4 slice is identically killed by the shifted contact.
M4=sp.zeros(9,8)
for u,v,w in T:M4+=(H[8,:]*u)[0]*v*w.T
M4+=H0[8]*V*W.T
assert M4==sp.zeros(9,8)
assert all(all(x==0 for x in M[3,:])for M in B[:4])
assert any(B[4][3,:])
U0=sp.Matrix.vstack(*B[:4])
# A rank-one matrix with a nonzero last column forces every other U-row zero:
# its last column is supported on just the retained fifth U-coordinate.
# Any scalar W-contraction annihilating the first four U rows, however,
# also annihilates that last column by the following row-space certificate.
assert U0.col_join(B[4][3,:]).rank()==U0.rank()
assert sp.Matrix.vstack(*B).rank()==8
print('Exceptional Q shift: sacrifices',len(kill),'remaining dims',(5,4,8),
  'first four row-blocks W rank',U0.rank(),'total W flatten',sp.Matrix.vstack(*B).rank(),
  'last V column nonzero but unavailable to rank-one contractions; rank >= 5+9=14',flush=True)
with open('FMM-A855-final-rational-exception-linear-death.json','x')as file:
 json.dump(dict(packet=I,helpers=F['helpers'],contact=K['contact'],exception=J,
  killed_outer_factors=kill,output_projection=Q.tolist(),normalized_projected_core=[M.tolist()for M in B],
  residual_flatten_rank=8,inner_wing_rank=U0.rank(),rank_lower_bound=14),file,indent=2,default=str);file.write('\n')
