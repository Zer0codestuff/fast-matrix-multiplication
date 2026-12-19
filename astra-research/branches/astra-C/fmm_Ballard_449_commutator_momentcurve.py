"""Finite general-position anchors avoid unknown vanishing terms in an alleged rank-8 scheme."""
from pathlib import Path
src=Path('fmm_Ballard_final_three_commutator_Koszul_image.py').read_text();exec(src[:src.index('\nO=[]\n')])
from sympy import Matrix
rec=load('C-FMM-386-Ballard-final-three-Koszul-image.json')[0];ids=rec['ids'];m=rec['mode']
A,B,C=make_terms(ids,m,None)
n=6
I=list(combinations(range(4),2));J3=list(combinations(range(4),3))
H=Matrix.zeros(24)
for i in range(4):
    r=J3.index(tuple(x for x in range(4) if x!=i))
    H[r*6:(r+1)*6,i*6:(i+1)*6]=(-1)**i*Matrix.eye(6)
W0=wedge_template(6)
def sp(M):
  N=Matrix.hstack(*M.T.nullspace()).T
  return Matrix.vstack(*(N*D for D in W0)).nullspace()
O=[]
for t in range(-18,50):
  if t==0:continue
  vals=[[t**d for d in range(5)]]+[list(Matrix.eye(5)[p,:]) for p in range(1,5)]
  J=[Matrix([v]) for v in vals]
  M0=[B*Matrix.diag(*list(v*A))*C.T for v in J]
  d=M0[0].det()
  if not d:continue
  inv=M0[0].inv()
  M=[q*inv for q in M0[1:]]
  U=native(6,(A,B,C));rr=U.rank()
  if rr>12:
    O.append(dict(t=t,det=str(d),rank=rr,proved='rank_upper'))
  elif rr==11:
    W,V=sp(U),sp(H*U.T)
    if len(V)>1:continue
    As=[[w[6*i:6*(i+1),:] for i in range(4)] for w in W]
    P=Matrix([[(As[s][i][u] if v==j else -As[s][j][u] if v==i else 0)
          for s,v in product(range(len(W)),range(4))] for (i,j),u in product(I,range(6))])
    C0=Matrix.vstack(*[M[i]*M[j]-M[j]*M[i] for i,j in I])
    a,b=P.rank(),P.row_join(C0).rank()
    if a==b:continue
    O.append(dict(t=t,det=str(d),rank=rr,W=len(W),V=len(V),wedge_rank=a,augmented_rank=b,proved='wedge_image'))
  else:continue
  print(len(O),O[-1],flush=True)
  Path('C-FMM-388-Ballard-case449-general-position-audit.json').write_text(json.dumps(dict(case=449,ids=ids,mode=m,anchors=O,required=33,proved=len(O)>=33),indent=2))
  if len(O)>=33:break
print('complete',len(O),flush=True)
