"""Recognize five 15-slot native tensors exactly as two copies of the Mat3 slice algebra."""
import argparse,collections,itertools,json,random,time
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=50);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
F=json.load(open('FMM-A882-joint-escape-pair-dictionary-free0.json'))
H=[W['native']for W in F['components']if len(W['native'])==15];assert len(H)==5
def compact(H):
 T=[];P=[]
 for k in 'uvw':
  A=sp.Matrix([O[k][i]for i in H]);_,J=A.rref();P.append(J)
  T.append(A[:,list(J)].tolist())
 return list(zip(*T)),P
def mat(T,s):
 M=sp.zeros(6,6)
 for u,v,w in T:
  if v[s]:M+=v[s]*sp.Matrix(u)*sp.Matrix([w])
 return M
def choose(T):
 L=[mat(T,s)for s in range(9)]
 rng=random.Random(14423)
 for w in [[1]*9,*[[int(i==j)for i in range(9)]for j in range(9)],*[[rng.randint(-2,2)for i in range(9)]for j in range(50)]]:
  M=sp.zeros(6,6)
  for q,A in zip(w,L):M+=q*A
  if M.det():return L,M,w
 raise ValueError('no invertible slice')
out=[];t0=time.monotonic()
for S in H:
 if time.monotonic()-t0>=a.seconds:break
 T,P=compact(S);assert list(map(len,P))==[6,9,6]
 L,N,w=choose(T);R=[N.inv()*A for A in L]
 V=[sp.eye(6)[:,i]for i in range(6)]
 for A in R:
  if A.rank()==2:V.extend(A.columnspace())
 V+=[sp.eye(6)[:,i]+sp.eye(6)[:,j] for i,j in itertools.combinations(range(6),2)]
 modules=[]
 for v in V:
  Q0=sp.Matrix.hstack(*[A*v for A in R]);B=Q0.columnspace()
  if len(B)!=3:continue
  C=sp.Matrix.hstack(*B)
  if all(C.row_join(A*C).rank()==3 for A in R):modules.append(C)
 hit=None
 for U,V in itertools.combinations(modules,2):
  if U.row_join(V).det()==0:continue
  M=U.row_join(V);X=[M.inv()*A*M for A in R]
  assert all(X0[:3,3:]==sp.zeros(3)and X0[3:,:3]==sp.zeros(3)for X0 in X)
  A=[W[:3,:3]for W in X];B=[W[3:,3:]for W in X]
  assert sp.Matrix.vstack(*[W.reshape(1,9)for W in A]).rank()==9
  Z=sp.symbols('z:9');W=sp.Matrix(3,3,Z);L0=[]
  for a0,b0 in zip(A,B):L0+=list(W*a0-b0*W)
  Y=sp.linear_eq_to_matrix(L0,Z)[0].nullspace()
  C=next((x.reshape(3,3)for x in Y if x.reshape(3,3).det()!=0),None)
  if C is None:continue
  U1=U.row_join(V*C);Y=[U1.inv()*A*U1 for A in R]
  assert all(Y0[:3,:3]==Y0[3:,3:]and not any(Y0[:3,3:])and not any(Y0[3:,:3])for Y0 in Y)
  hit=dict(normalizing_slice=w,left_normalizer=N.inv().tolist(),similarity=U1.tolist(),
      mat3_slice_basis=[X0[:3,:3].tolist()for X0 in Y])
  break
 print(S,'exact algebra recognition',bool(hit),'modules',len(modules),flush=True)
 out.append(dict(slots=S,pivot_coordinates=P,certificate=hit))
B=[[sp.Matrix([O[k][i]for i in S])for k in 'uvw']for S in H]
graphs=[]
for i,j in itertools.combinations(range(len(H)),2):
 D=[U.rank()+V.rank()-U.col_join(V).rank()for U,V in zip(B[i],B[j])]
 graphs.append([i,j,D]);print('cells',i,j,'modal intersections',D,flush=True)
with open('FMM-A884-verify-five-outer-cell-algebras.json','x')as file:
 json.dump(dict(results=out,pairwise_modal_intersections=graphs,
    reference_rank_lower='Yang, arXiv:2609.14393v3, ceil((24m+2)/5) at n=m=3 gives 15.'),file,indent=2,default=str);file.write('\n')
