"""Complete affine A-direction equations for the 10 exact locked line family."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M,fmpq_mpoly_ctx
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F258_stock_arithmetic_exact_beam import get
from F371_orly74_full_rational_arc_endpoints import polys
from F40_cross_group_rank_substitution import cols,rows,ys
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from itertools import combinations_with_replacement
import json,sys
J=json.load(open('F443-ORLY74-A-LOCKED-RATIONAL-ARCS-pure-k32.json'));q,T=get(J['source']);n=len(T);A,B,C=[[U[j]for U in T]for j in range(3)];a,b,c=map(len,T[0]);R=[];Z=[];RA=[];RC=[]
for L in J['arcs']:
 if not L.get('exact'):continue
 jj=int(list(L['direction'])[0]);P0=[P(list(map(Q,polys(U))))for U in L['numerators']];T0=[];offset=0
 for d,K in zip((a,b,c),(A,B,C),strict=True):
  W=[primitive(P0[offset+e*d:offset+(e+1)*d])for e in range(n)];offset+=n*d
  H=[]
  for i,V in enumerate(W):
    p0=next(j for j,w in enumerate(K[i])if w);U=K[i][p0]/V[p0](0);assert [U*u(0)for u in V]==K[i]
    H.append([U*u[1]for u in V]);
  T0.append(H)
 if any(w for v in T0[0]for w in v):R.append(jj);RA.append(T0[0]);Z.append((jj,T0[0]))
 elif any(w for v in T0[2]for w in v):RC.append((jj,T0[2]))
print('A directions',R,'C directions',[j for j,T in RC],flush=True)
D=len(R);assert M([[w for v in H for w in v]for H in RA]).rank()==D
A0=matdyad(A,C);I=ys(A0.transpose());Z0=sorted(set(range(a*c))-set(I));U=rows(A0,I).inv();V=rows(A0,Z0);B0=M(B)
Z=[]
for A1 in RA:
 F=matdyad(A1,C);M1=U*rows(F,I);E=rows(F,Z0)-V*M1;assert not any((E*B0).entries());Z.append((M1,E))
mon=list(combinations_with_replacement(range(D),2));P0=[]
for i,j in mon:
 M0,E0=Z[i];M1,E1=Z[j];H=E0*(M1*B0)
 if i!=j:H+=E1*(M0*B0)
 P0.append(H.entries())
M0=M(P0).transpose();IX=ys(M0.transpose());CT=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(D)));F=[]
for V in rows(M0,IX).tolist():
 X=CT.from_dict({tuple(int(i==k)+int(j==k)for k in range(D)):w for (i,j),w in zip(mon,V,strict=True)if w});F.append(str(X))
conv=lambda X:[[[str(w)for w in v]for v in U]for U in X]
O=dict(source=J['source'],known_tangent_slots=R,quadratic_rank=len(F),equations=F,A_directions=conv(RA),C_directions=conv([T for i,T in RC]),C_direction_labels=[i for i,T in RC]);print('exact quadrics',len(F),flush=True);open('F454-ORLY74-A-LOCKED-AFFINE-QUADRICS.json','w').write(json.dumps(O,separators=(',',':'))+'\n')
