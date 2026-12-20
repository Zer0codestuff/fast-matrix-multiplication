"""Exact refinement: a square in the combined observed-minor row span forbids a full rank-one basis."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_chart_witness.py').read_text();i0=H.index('J=json.loads(Path(a.source)');tail=H[i0:];exec(H[:i0]);
from sympy import fraction,cancel

def get_D(M,k,u):
 # Sample only to suggest a polynomial pivot. The following exact identities certify it.
 pts=[{}] if not u else [dict(zip(u,a)) for a in __import__('itertools').product((1,-1,2,0),repeat=len(u))]
 maxrank=0;best=None
 for pt in pts:
  F=M.subs(pt,simultaneous=True) if pt else M
  R,J=DomainMatrix.from_Matrix(F).to_field().rref();J=list(J);r=len(J)
  if r<=maxrank or k is not None and r<k:continue
  if k is not None:J=J[:k]
  I=list(F[:,J].T.rref()[1]);I=I[:len(J)];B=M[I,J]
  BP=DomainMatrix.from_Matrix(B);de=BP.domain.to_sympy(BP.det())
  if not de:continue
  if k is not None:return de,I,J
  maxrank=r;best=(I,J,BP,de)
  K=[j for j in range(M.cols) if j not in J]
  if not K:return Matrix.eye(M.cols),J
  Q=DomainMatrix.from_Matrix(M[I,K]);B0,Q0=BP.unify(Q);R0,den0=B0.solve_den(Q0);Z=R0.to_Matrix();den=R0.domain.to_sympy(den0)
  V=Matrix.zeros(M.cols,len(K))
  for j,jj in enumerate(J):V[jj,:]=-Z[j,:]
  for j,jj in enumerate(K):V[jj,j]=den
  if all(expand(e)==0 for e in M*V):
   A0=Matrix.zeros(r,M.cols)
   for j,jj in enumerate(J):A0[j,jj]=1
   for j,jj in enumerate(K):A0[:,jj]=Z[:,j]/den
   return A0,J
 if k is not None:return None
 if best is None:return Matrix.zeros(0,M.cols),[]
 raise AssertionError(('sample pivots did not certify generic rank',M.shape,maxrank,u))

def generic(T,M,h,d,k,u):
 b,c=M.shape;pv=get_D(M,k,u)
 if pv is None:return None
 de,I,J=pv;D=M[I,J];I0=[a for a in range(b) if a not in I];J0=[a for a in range(c) if a not in J];D0=D.adjugate();N=Matrix.zeros(c,len(J0));Q=Matrix.zeros(len(I0),b);A=-D0*M[I,J0];B=-M[I0,J]*D0
 for i,j in enumerate(J):N[j,:]=A[i,:];Q[:,I[i]]=B[:,i]
 for i,j in enumerate(J0):N[j,i]=de
 for i,j in enumerate(I0):Q[i,j]=de
 N=N.applyfunc(expand);Q=Q.applyfunc(expand)
 V=[(s*N).applyfunc(expand) for s in T];W=[(Q*s).applyfunc(expand) for s in T]
 if b>=d and (bb:=get_D(Matrix.hstack(*V),d,u)) is not None:return [de,bb[0]],['B',I,J,bb[1],bb[2]]
 if c>=d and (cc:=get_D(Matrix.vstack(*W),d,u)) is not None:return [de,cc[0]],['C',I,J,cc[1],cc[2]]
 VV=[sum((u*s for u,s in zip(hh,V)),Matrix.zeros(*V[0].shape)).applyfunc(expand) for hh in h];WW=[sum((u*s for u,s in zip(hh,W)),Matrix.zeros(*W[0].shape)).applyfunc(expand) for hh in h]
 both=Matrix([[*list(s),*list(t)] for s,t in zip(VV,WW)]);rr=get_D(both,d-1,u)
 if rr is None:return None
 G1=qq(VV,u).col_join(qq(WW,u));unique=list(dict.fromkeys(r for r in map(tuple,G1.tolist()) if any(r)));G=Matrix(unique);G0,jj=get_D(G,None,u);n=d-1;IJ=[(i,i) for i in range(n)]+list(combinations(range(n),2));
 orig={tuple(q):i for i,q in enumerate(G1.tolist())};origrows=[orig[q] for q in unique]
 if len(jj)>math.comb(d,2)-(d-1):
  gg=get_D(G,math.comb(d,2)-(d-1)+1,u);return [de,rr[0],gg[0]],['quadrics',I,J,rr[1],rr[2],[origrows[i] for i in gg[1]],gg[2]]
 K0=DomainMatrix.from_Matrix(G0).to_field().nullspace().to_Matrix();Z=[]
 for row in K0.tolist():
  M0=Matrix.zeros(n,n)
  for v,(i,j) in zip(row,IJ):M0[i,j]=M0[j,i]=v
  Z.append(M0)
 if not Z:return None
 Kn=DomainMatrix.from_Matrix(Matrix.vstack(*Z)).to_field().nullspace().to_Matrix();
 if not Kn.rows:return None
 vv=list(Kn[0,:]);Den=math.prod(fraction(cancel(q))[1] for q in vv);vv=[cancel(q*Den) for q in vv];jv=next(j for j,w in enumerate(vv) if w!=0)
 w=Matrix([[vv[i]*vv[j]*(1 if i==j else 2) for i,j in IJ]])
 ii=list(DomainMatrix.from_Matrix(G[:,jj].T).to_field().rref()[1]);A=G[ii,jj];Piv=DomainMatrix.from_Matrix(A).to_field();gd=Piv.domain.to_sympy(Piv.det());C=Piv.transpose().solve_den(DomainMatrix.from_Matrix(w[:,jj].T).convert_to(Piv.domain));coeff=C[0].to_Matrix().T/C[0].domain.to_sympy(C[1]);
 # Directly verify the polynomial square belongs to the selected minors span over Q(parameters).
 assert all(cancel(e)==0 for e in coeff*G[ii,:]-w)
 coeffden=math.prod(fraction(cancel(s))[1] for s in list(coeff));flags=[de,rr[0],gd,vv[jv],coeffden]
 return flags,['square',I,J,rr[1],rr[2],[origrows[i] for i in ii],jj,list(map(str,vv)),list(map(str,coeff))]

def search(T,M,h,d,k,u,depth=0):
 if depth>8:return {'unresolved':'depth'}
 D=generic(T,M,h,d,k,u)
 if not D:return {'unresolved':'no witness'}
 flags,cert=D
 if not u:return dict(proved='point',flags=list(map(str,flags)),cert=cert)
 ff={}
 for f in flags:
  pp=Poly(cancel(f),*u,domain='QQ');assert pp
  _,aa=factor_list(pp)
  for g,j in aa:ff[str(g.monic().as_expr())]=g
 if not ff:return dict(proved='constant',flags=list(map(str,flags)),cert=cert)
 O=[];good=True
 for g,f in ff.items():
  if f.total_degree()!=1:O.append({'eq':g,'branch':{'unresolved':'nonlinear'}});good=False;continue
  q=f.as_expr();v=next(x for x in u if f.coeff_monomial(x));s=-q.subs(v,0)/f.coeff_monomial(v)
  w=search(T,M.subs(v,s),h,d,k,tuple(x for x in u if x!=v),depth+1);O.append({'eq':g,'branch':w});good&='proved'in w
 return {('proved' if good else 'unresolved'):'factors','flags':list(map(str,flags)),'cert':cert,'branches':O}
tail=tail.replace("for ell,q in enumerate(z['strata']):","for ell,q in enumerate(z['strata']):\n   print('start',ix,ell,q['vars'],flush=True)");exec(tail)
