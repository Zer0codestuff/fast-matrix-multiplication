"""Independent exact obstruction for four independent hook-lift squares."""
from fmm_a1902_hook_kernel_pilot import *
import collections
def canonmat(w):
 X=sp.zeros(4,4);I=iter(w)
 for i in range(4):
  for j in range(i,4):X[i,j]=X[j,i]=next(I)
 return X
def main():
 S,*_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 L=prep([[S[k0]for k0 in J]for J in (H[0],H[3])],[0,1,2])
 M=[x[0]for x in L];W=[A0.col_join(sp.zeros(3,4))for A0 in M[0]]+[sp.zeros(3,4).col_join(B0)for B0 in M[1]]
 A=json.load(open('FMM-A1902-hook-kernel-pilot-result.json'));R=[]
 for d in A:
  for t in d['cases']:
   if t['quadratic_rank']!=7:continue
   u=sp.Matrix([t['u']]);c=sp.Matrix(d['C']);rv=lambda T:sp.Matrix(list(T))
   Q=sp.Matrix.hstack(*[(T*c).col_join((u*T).T)for T in W]);ind=Q.rref()[1];assert len(ind)==4
   SA=sp.Matrix.hstack(*[rv(mx(W,v))for v in Q.nullspace()])
   A0=annih(SA)
   Ps=[W[i]for i in ind]
   v1,v2,v3,v4= [v for v in sp.eye(4).columnspace()]
   def evals(v):
    M=mx(Ps,v)
    return A0*rv((u*M*c)[0]*M-(M*c)*(u*M))
   P=[evals(v)for v in [v1,v2,v3,v4]]
   V=sp.Matrix.hstack(*[P[i]if i==j else evals(v1*0+sp.eye(4)[:,i]+sp.eye(4)[:,j])-P[i]-P[j]
                           for i in range(4)for j in range(i,4)])
   assert V.rank()==7
   K=[canonmat(v)for v in V.nullspace()]
   x=sp.symbols('p:3')
   A1=mx(K,x)
   Det=sp.factor(A1.det())
   r=sp.Matrix.hstack(*K).rank()
   T0=next((mx(K,z)for z in it.product(range(5),repeat=3)if mx(K,z).det()!=0),None)
   res={'u':t['u'],'C':d['C'],'marginal':r,'det':str(Det)}
   if T0 is None:
    assert Det==0
    if r==4:
     res['state']='invalid_singular_support'
    else:
     B=sp.Matrix.hstack(*K);P0=sp.eye(4)[list(B.T.rref()[1]),:]
     Q1=[P0*V0*P0.T for V0 in K]
     rho, ideals=r1span(Q1)
     res.update(kernel_R1_span=rho,ideals=ideals,state='not_excluded_R1' if rho==3 else 'invalid_kernel_not_R1_spanned')
     if rho==3 and all(M.rank()==1 for M in K):
      corners=[];constraints=[]
      H0=sp.eye(20)
      for X in K:
       q=next(X[:,j] for j in range(4) if any(X[:,j]))
       M=mx(Ps,q); aa=(u*M*c)[0]
       Bs=M*c; Cs=u*M
       if aa:
        DD=Bs*Cs/aa;B0=sp.zeros(A0.rows,0)
       elif any(Bs) and not any(Cs):
        cc=next(sp.eye(4)[i,:]/c[i]for i in range(4)if c[i])
        DD=Bs*cc;B0=sp.Matrix.hstack(*[A0*rv(Bs*V.T)for V in c.T.nullspace()])
       elif any(Cs) and not any(Bs):
        bb=next(sp.eye(6)[:,i]/u[i]for i in range(6)if u[i])
        DD=bb*Cs;B0=sp.Matrix.hstack(*[A0*rv(V*Cs)for V in u.nullspace()])
       else:continue
       v=A0*rv(M-DD)
       if B0.row_join(v).rank()>B0.rank():
        N=B0.row_join(v);Z=sp.Matrix.vstack(annih(H0),annih(N))
        kernels=Z.nullspace();H0=sp.Matrix.hstack(*kernels)if kernels else sp.zeros(A0.rows,0)
        constraints.append(B0)
      res['residue_common_line_dimension']=H0.cols
      res['affine_constraints']=len(constraints)
      if constraints and (not H0.cols or any(B0.row_join(H0).rank()==B0.rank()for B0 in constraints)):
       res['state']='invalid_fixed_residue_line'
      res['quadrics_in_allowed_line_rank']=(annih(H0)*V).rank()
      if res['state']=='not_excluded_R1':
       vv=[next(X[:,j] for j in range(4) if any(X[:,j]))for X in K]
       VV=sp.Matrix.hstack(*vv)
       assert VV.rank()==3
       v4=next(q for q in sp.eye(4).columnspace()if VV.row_join(q).rank()==4)
       h=sp.symbols('p:3')
       q=VV*sp.Matrix(h)+v4
       N=annih(H0)
       K0=sp.groebner(list(N*evals(q)), *h)
       res['fourth_signature_ideal']=list(map(str,K0))
       if list(K0)==[1]:
        res['state']='invalid_fourth_signature'
       else:
        sol=sp.solve(list(K0),h,dict=True);res['solutions']=list(map(str,sol))
        res['lift_triples']=[str([(u*mx(Ps,q.subs(so))*c)[0], (u*mx(Ps,q.subs(so))),mx(Ps,q.subs(so))*c]) for so in sol]

      for X in K:
       q=next(X[:,j] for j in range(4) if any(X[:,j]))
       M=mx(Ps,q)
       aa=(u*M*c)[0]
       corners.append((str(aa),bool(any(u*M)),bool(any(M*c))))
      res['forced_dyad_signatures']=corners
      if any(aa=='0' and b and c0 for aa,b,c0 in corners):
       res['state']='invalid_hook_signature'
   else:
    T=T0.inv()
    C0=[S1*T*S2-S2*T*S1 for S1,S2 in it.combinations(K,2)]
    viol=next((a for J in C0 for a in J if a),0)
    res.update(state='invalid_noncommuting' if viol else 'commuting',witness=str(viol))
   R.append(res);print(res)
 print(collections.Counter(d['state']for d in R))
 with open('FMM-A1905-hook-kernel-fourth-result.json','x')as file:json.dump(R,file,indent=2,default=str)
if __name__=='__main__':main()
