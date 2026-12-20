"""Compact exact 9 A + 3 C + 2 packet basis parameters."""
from flint import fmpq as Q,fmpq_mat as M,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F205_multivariate_B_pencil_Krylov import closure
from F366_orly74_full_exact_tangent import Chart
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
import json,gzip,hashlib
J=json.load(open('F457-ORLY74-A-LOCKED-JOINT-CONTROLS-carrier0.json'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);conv=lambda x:[[list(map(Q,v))for v in U]for U in x];A0=conv(J['A_directions']);C0=conv(J['C_shifts']);assert (len(A0),len(C0))==(9,3)
P=matdyad(A,C);I=ys(P.transpose());K=sorted(set(range(a*c))-set(I));PD=rows(P,K);PI=rows(P,I).inv();B0=M(B)
F=[matdyad(U,C)for U in A0]+[matdyad(A,U)for U in C0]+[matdyad(U,V)for U in A0 for V in C0];W=[];E=[]
for X in F:
 L=PI*rows(X,I);W.append(L);E.append(rows(X,K)-PD*L)
V0=closure(B0,W,E);assert V0.ncols()==53
S=ys(V0.transpose());L0=rows(V0,S).inv();assert V0*(L0*rows(B0,S))==B0
for U,V in zip(W,E,strict=True):
 assert not any((V*V0).entries());Z=U*V0;assert V0*(L0*rows(Z,S))==Z
# Every chosen A direction keeps A33=A49, so after B was solved we are
# free to perform the two explicit off-diagonal packet changes.
g,h=33,49;assert A[g]==A[h] and all(U[g]==U[h]for U in A0)
pr=(1<<61)-1;X=Chart(J['source'],pr);G=X.physical_gl();Y=[]
for U in A0:Y.append(X.normalize(M(U),M(n,c)))
for V in C0:Y.append(X.normalize(M(n,a),M(V)))
for i,j in [(g,h),(h,g)]:
 V=M(n,c)
 for l,w in enumerate(C[i]):V[j,l]=-w
 Y.append(X.normalize(M(n,a),V))
md=lambda K:nmod_mat([[rational_mod(w,pr)for w in v]for v in K],pr).transpose()
assert md(G).rank()==101 and md(G+Y).rank()==115
out=dict(source=J['source'],A_directions=J['A_directions'],C_directions=J['C_shifts'],pivot_rows=I,invariant_basis=[[str(w)for w in v]for v in V0.tolist()],invariant_row_pivots=S,full_tensor_identity=True,all_operator_blocks=39,total_transverse_dimension=14,gauge_dim=101,packet=[g,h],packet_matrix='H=[[1,s0],[s1,1]]; B-pair is transformed by reciprocal transpose while C-pair by H, using paired-column convention',scope='Exact rational joint equality over Q(12 input-control variables,2 packet basis variables); locally differential rank14 modulo physical gauges at center. No full locked component dimension or rank73 asserted.')
raw=json.dumps(out,separators=(',',':')).encode();h0=hashlib.sha256(raw).hexdigest();with0='F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz'
with gzip.open(with0,'wb')as f:f.write(raw)
print(dict(file=with0,sha=h0,dimension=14,invariant=53,atom_count=len(F),exact_replay=True),flush=True)
