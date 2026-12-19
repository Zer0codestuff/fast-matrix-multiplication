"""Can a rational diagonal shift retain 15 core dyads and just three exterior dyads?"""
from pathlib import Path
import argparse,json,time
import sympy as sp

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('lock',type=Path);p.add_argument('out',type=Path);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());C=json.loads(a.lock.read_bytes());P=Z['packet'];J=[297,300,302,310];relation=list(map(sp.Rational,C['signed_outside_W_pair_relation']));Usel=C['U_basis_slots'];Wsel=C['W_basis_slots'];ui=C['U_core_coord'];wi=C['W_core_coord'];
 def coords(axis,I,allrows):
  k='uvw'[axis];M=sp.Matrix.hstack(*(sp.Matrix(T[k][i])for i in I));ix=tuple(M.T.rref()[1]);assert len(ix)==len(I);N=M.extract(ix,range(M.cols)).inv();D={i:N*sp.Matrix([T[k][i][j]for j in ix])for i in allrows};assert all(M*x==sp.Matrix(T[k][i])for i,x in D.items()if i in P);return D
 U=coords(0,Usel,P);W=coords(2,Wsel,P+J);M0=sp.Matrix([T['v'][i]for i in P]);vi=tuple(M0.rref()[1]);assert len(vi)==14;V={i:sp.Matrix([T['v'][i][k]for k in vi])for i in P+J};
 S=[sum((V[i][j]*U[i]*W[i].T for i in P),sp.zeros(7,8))for j in range(14)];M=sum((g*V[i]*W[i].T for i,g in zip(J,relation)),sp.zeros(14,8));assert M.rank()==2;Vmat=sp.Matrix.hstack(*(sp.Matrix(T['v'][i])for i in P));Vsub=sp.Matrix.hstack(*(V[i]for i in P));vcols=Vsub.rref()[1];Vlift=Vmat[:,list(vcols)]*Vsub[:,list(vcols)].inv();Wlift=sp.Matrix.hstack(*(sp.Matrix(T['w'][i])for i in Wsel));Mraw=sum((g*sp.Matrix(T['v'][i])*sp.Matrix(T['w'][i]).T for i,g in zip(J,relation)),sp.zeros(len(T['v'][0]),len(T['w'][0])));assert Vlift*M*Wlift.T==Mraw
 ext=[(i,j)for i in range(7)for j in range(8)if i not in ui or j not in wi];
 def expose(N):return sp.Matrix([N[i,j]for i,j in ext]);
 O=sp.Matrix.hstack(*(expose(U[i]*W[i].T)for i in C['extra_rank_one_slots']));assert O.rank()==3
 H=sp.Matrix.hstack(*O.T.nullspace()).T;X=sp.Matrix(sp.symbols('x:7'));eq=[];meta=[]
 for i,s in enumerate(S):
  Y=H*expose(s+X*M[i,:]);
  for j,y in enumerate(Y):
   if y!=0:eq.append(y);meta.append([i,j]);
 A,b=sp.linear_eq_to_matrix(eq,list(X));R=A.rank();AU=A.row_join(b).rank();
 W0=None
 if AU>R:
  W0=next(x for x in A.T.nullspace()if (x.T*b)[0]);assert W0.T*A==sp.zeros(1,7)
 result=None if AU>R else [list(map(str,tuple(v)))for v in sp.linsolve((A,b),list(X))]
 # The exterior image is affine in a single outside-U coordinate.
 variables=list(X);current=sp.Matrix.hstack(*(H*expose(s+X*M[i,:])for i,s in enumerate(S)));active=sorted(set().union(*(w.free_symbols for w in current)),key=str);assert len(active)==1;var=active[0]
 from sympy.matrices.normalforms import smith_normal_form
 SN=smith_normal_form(current,domain=sp.QQ.poly_ring(var));diag=[sp.expand(SN[i,i])for i in range(min(SN.shape))if SN[i,i]!=0];assert len(diag)<=2
 exterior_span=dict(active_coordinate=str(var),generic_dimension=3+len(diag),nonzero_invariant_factors=list(map(str,diag)),rational_exception_roots=sorted({str(r)for f in diag for r in sp.polys.polytools.ground_roots(f,var)}));
 exterior_span['exception_ranks']=[(t,3+current.subs(var,sp.Rational(t)).rank())for t in exterior_span['rational_exception_roots']]
 raw_exterior=sp.Matrix.hstack(*(expose(s+X*M[i,:])for i,s in enumerate(S)));Bcols=raw_exterior.rref()[1];assert len(Bcols)==5
 grade_basis=[list(map(str,raw_exterior[:,j]))for j in Bcols]
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),lock=str(a.lock),equation_count=len(eq),projected_correction_rank=M.rank(),core_pair_dimension=36,observed_old_exterior_span=3,exterior_span=exterior_span,external_positions=ext,external_basis_column_indices=Bcols,external_grade_basis=grade_basis,rank_coefficients=R,rank_augmented=AU,possible_slides=result,infeasible_certificate=None if W0 is None else dict(multipliers=[dict(slice_and_row=m,value=str(v))for m,v in zip(meta,W0)if v],right_hand_side=str((W0.T*b)[0])),elapsed=time.monotonic()-start,scope='Any 18-term representation with at least 15 pair dyads in the 6×6 core would use at most three exterior dyads. The old V quotient already requires their exact 3D outside span, so all perturbed slices must lie in it modulo core. These are exact rational linear equations in the common shift; no assertion for representations with four or more exterior dyads.'),f,indent=2);f.write('\n')
 print(dict(rank=R,augmented=AU,slides=result,exterior_span=exterior_span,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
