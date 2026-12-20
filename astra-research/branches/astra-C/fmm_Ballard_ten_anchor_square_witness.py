"""Exact refinement: a square in the combined observed-minor row span forbids a full rank-one basis."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_chart_witness.py').read_text();i0=H.index('J=json.loads(Path(a.source)');tail=H[i0:];exec(H[:i0]);
from sympy import fraction,cancel

def get_D(M,k,u):
 D=DomainMatrix.from_Matrix(M).to_field();R,J=D.rref();J=list(J);r=len(J)
 if k is None:return R.to_Matrix()[:r,:],J
 if r<k:return None
 J=J[:k];I=list(D.to_Matrix()[:,J].T.rref()[1]);I=I[:k];de=D.domain.to_sympy(DomainMatrix.from_Matrix(M[I,J]).to_field().convert_to(D.domain).det());return de,I,J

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
 G=qq(VV,u).col_join(qq(WW,u));G0,jj=get_D(G,None,u);n=d-1;IJ=[(i,i) for i in range(n)]+list(combinations(range(n),2));
 if len(jj)>math.comb(d,2)-(d-1):
  gg=get_D(G,math.comb(d,2)-(d-1)+1,u);return [de,rr[0],gg[0]],['quadrics',I,J,rr[1],rr[2],gg[1],gg[2]]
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
 return flags,['square',I,J,rr[1],rr[2],ii,jj,list(map(str,vv)),list(map(str,coeff))]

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
exec(tail)
