"""Compare the cone with the product of packet flip and A splitting forms."""
from flint import nmod_mat,fmpq_mat,fmpq
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
import json,gzip,sys
J=json.load(open('F431-ORLY74-A-COLLISION-QUADRATIC-MAP-p2305843009213693951.json'));K=json.load(open('F435-ORLY74-A-COLLISION-TANGENT-ALIGNMENT.json'));p=J['prime'];mon=[tuple(a)for a in J['monomials']];W=fmpq_mat([list(map(fmpq,v))for v in K['split_matrix']]);assert W.rank()==5
M=fmpq_mat([[W[i,v]if u==t else 0 for u,v in mon]for t in range(2)for i in range(W.nrows())]);assert M.rank()==10
A=nmod_mat(len(J['normal_modular_row_indices']),len(mon),p)
for i,v in J['normal_modular_basis']:A[i//len(mon),i%len(mon)]=int(v)
B=nmod_mat([[rational_mod(w,p)for w in v]for v in M.tolist()],p);C=nmod_mat([*A.tolist(),*B.tolist()],p);assert A.rank()==B.rank()==C.rank()==10
out=dict(source=J['source'],modular_rowspace_identical=True,split_rank=5,exact_AB_flip_forms=[0,1],p=p)
if len(sys.argv)>1:
 X=json.load(gzip.open(sys.argv[1],'rt'));D=fmpq_mat(X['exact_rows'],len(mon));L={m:i for i,m in enumerate(mon)}
 for m,V in zip(X['monomials'],X['normal_exact_cols'],strict=True):
   j=L[tuple(m)]
   for i,w in V:D[i,j]=fmpq(w)
 E=fmpq_mat([*D.tolist(),*M.tolist()]);assert D.rank()==E.rank()==10
 out.update(exact_normal=sys.argv[1],exact_rowspace_identical=True,homogeneous_ideal='(s0,s1) * (y0,y1,y2,y3,y4)',linear_components_dimensions_mod_gauge=[18,15],intersection_dimension_mod_gauge=13,scope='Quadratic initial equations only; higher initial equations may cut either linear piece. Not a full tangent-cone claim without actual local families.')
print(out,flush=True);open('F436-ORLY74-A-COLLISION-QUADRATIC-IDEAL.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
