"""Finite exact replay for the only remaining rank-eight gap-two bank."""
from fmm_a1906_hook_exact_covector_lines import *
def main():
 W=canonical();P=[annih(sp.Matrix.hstack(*[sp.Matrix(list(w))for w in B]))for B in W]
 C=sp.Matrix([[0,1,0,-1],[1,0,1,0],[0,0,0,1],[0,0,1,0]])
 B=[sp.Matrix([[-1,-1,1],[0,-1,1],[0,0,1]]),sp.Matrix([[-1,1,0],[0,-1,1],[0,0,1]])]
 assert C.det()!=0 and all(U.det()!=0 for U in B)
 assert all(P[1-j]*sp.Matrix(list(B[j]*M*C))==sp.zeros(8,1)for j in range(2)for M in W[j])
 E=sp.eye(4).columnspace();nativeC=[E[0],E[1],E[1]-E[3],E[0]+E[2]]
 assert all((nativeC[j].T*C).col_join(nativeC[(j+2)%4].T).rank()==1 for j in range(4))
 nativeB=[sp.Matrix([[1],[0],[0]]),sp.Matrix([[0],[0],[1]]),sp.Matrix([[1],[0],[0]]),sp.Matrix([[1],[1],[1]])]
 BB=[[(0,0,1),(0,1,0),(1,0,0),(1,1,-1)],[(0,0,1),(0,1,-1),(1,-1,0),(1,0,0)]]
 Js=[[(2,3),(0,3)],[(2,3),(0,3)]]
 out=[]
 T0=[[sp.Matrix.hstack(*[(sp.Matrix([u])*X).T for X in W[j]])for u in BB[j]]for j in range(2)]
 for j in range(2):
  for i in range(2):
   r0=2*j+i
   good=[r for r,(u,E0)in enumerate(zip(BB[j],T0[j])) if (sp.Matrix([u])*nativeB[r0])[0] and E0.row_join(nativeC[r0]).rank()==2]
   assert good==list(Js[j][i])
   K0=[v for r in good for v in T0[j][r].nullspace()]
   assert sp.Matrix.hstack(*K0).rank()==4
   out.append(dict(sector=j,native=i,good=good,distinct_kernels_join_rank=4))
 for i,j in it.product(range(2),repeat=2):
  ans=[]
  for h,k in it.product(Js[0][i],Js[1][j]):
   U,V=T0[0][h],T0[1][k];M=sp.Matrix.hstack(*U.columnspace());N=sp.Matrix.hstack(*V.columnspace())
   sol=(M.row_join(-N)).nullspace();K=sp.Matrix.hstack(*[M*x[:2,:]for x in sol])if sol else sp.zeros(4,0)
   if K.cols and K.rank()==1 and (K.row_join(nativeC[i]).rank()==1 or K.row_join(nativeC[2+j]).rank()==1):continue
   if K.cols:
    ans.append(dict(left=h,right=k,dim=K.rank(),rays=[list(map(str,v))for v in K.columnspace()]))
    if K.rank()==1:
     assert K.row_join(nativeC[i]).row_join(nativeC[2+j]).rank()==3
  out.append(dict(omitted=[i,j],compatible=ans))
 # Same-sector omission: canonical primary complement and exact four secondary forms.
 x,y,z,t=sp.symbols('x y z t')
 M0=sp.Matrix([[x,0,-z,0],[-y,-y-z,z,y],[0,t,y*0,y]])
 assert P[0]*sp.Matrix(list(M0))==sp.zeros(8,1)
 Z=M0.subs({x:y,t:-y-z})
 assert sp.Matrix([[1,1,-1]])*Z==sp.zeros(1,4)
 assert (sp.Matrix([[0,0,1]])*Z)==sp.Matrix([[0,-y-z,0,y]])
 assert (sp.Matrix([[1,0,0]])*Z)==sp.Matrix([[y,0,-z,0]])
 M1=sum((u*V for u,V in zip([x,y,z,t],W[1])),sp.zeros(3,4))
 assert sp.Matrix([[1,-1,0]])*M1==sp.Matrix([[0,y-z,0,x]])
 assert sp.Matrix([[0,0,1]])*M1==sp.Matrix([[-x-y-t,0,-x-y+z-t,0]])
 G=sp.Matrix([[sp.expand(f).coeff(g)for g in [x,y,z,t]]for f in [x,y-z,-x-y+z-t,-x-y-t]])
 assert G.det()!=0
 u,v,w=sp.symbols('u v w')
 A=sp.Matrix.hstack(*[(sp.Matrix([[u,v,w]])*Q)[:,2:].T for Q in W[1]])
 # Vertical bars classify rank≤1 after mod C_N0 along both native C directions.
 g=sp.groebner([A[:,J].det()for J in it.combinations(range(4),2)],u,v,w)
 for q in [w*(u+v),v*(u+v),w*v]:
  assert g.reduce(q)[1]==0
 # The remaining rank-one directions are precisely (0,0,1),(1,-1,0):
 # from the three products, w≠0 forces u=v=0; w=0 gives v(u+v)=0.
 # When v=0 also, the residual minor yields u²=0.
 assert list(sp.groebner([pol.subs({w:0,v:0})for pol in g],u))==[u**2]
 out.append(dict(sector_swap_C=C.tolist(),sector_swap_B=[M.tolist()for M in B],same_sector_secondary_gcd=list(map(str,g)),secondary_forms_det=str(G.det())))
 with open('FMM-A1941-eight-packet-native-rank-one-screen-result.json','x')as file:json.dump(out,file,indent=2,default=str)
 print(out)
if __name__=='__main__':main()
