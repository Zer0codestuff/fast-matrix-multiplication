"""Both swapped and common inner plane: enforce all compatibilities and the missing normal blocks."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,ast
src=Path('fmm_p7_repeatP_W4_swapped_cross_observation.py').read_text();exec(src[:src.index('O={}\nfor ph')])
O={};F0=json.loads(Path('C-FMM-628-repeatP-W4-swapped-pair-identity.json').read_text());a,b=s.symbols('a b')
def pc(x):return s.Poly(s.expand(x),w,domain=D).rem(wp).as_expr().expand()
def M(X):return X.applyfunc(pc)
for sig,d0 in F0.items():
 raw=list(map(s.sympify,d0['basis']))
 if raw==[1]:continue
 old=s.groebner(raw,a,b,t,u,v,l,w,domain='QQ',order='grevlex')
 if old.reduce(a*a)[1] or old.reduce(b*b)[1]:
  print(sig,'not certified coincident',flush=True);continue
 old=s.groebner([*old,a,b],t,u,v,l,a,b,w,domain='QQ',order='grevlex')
 ph=int(sig[0]);pp=ast.literal_eval(sig[2:]);LL=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));CL=LL.applyfunc(lambda x:x*x);MY=mat((LL.T*H.T).col_join(CL.T).inv()[:,2:])
 GK=mat(K.T*H*K);GL=mat(LL.T*H*LL);C=mat(K.T*H*LL);E=mat(K.T*H*MY);F=mat(MX.T*H*LL);CH=mat(MX.T*H*MY)
 lam=s.diag(u,v,l);B0=lam*By[list(pp),:];J=M(CH+Ax.T*B0);detJ=pc(J.det());JJ=M(J.adjugate());DG=M(detJ*C-E*JJ*F);DP=M(GK.inv()*DG)
 gk=pc(GK.det());AZ=IW[2,:];BZ=IW[2,list(pp)]
 E1=M(AZ*B0);E2=M(Ax.T*lam*BZ.T);Ez=pc(gk*DP.det()*(AZ*lam*BZ.T)[0]-2*detJ**2)
 # On a coincident plane the common-line system must vanish on all y, not just a single direction.
 AY=mat(s.Matrix([[w**(2*i),-1] for i in range(3)]));GY=mat(s.Matrix([[-2*w**i/3,-2*w**(2*i)/3] for i in range(3)]));
 AL=mat(W*(-MY.T*H.T*LL).col_join(s.zeros(1,2)));GL0=cent(W,mat((-MY.T*H.T*LL).col_join(s.zeros(1,2))));
 QQ=M(mat(F.inv())*J);PP=M(mat(GK.inv())*(C*QQ-E));XX=M(mat(F.T.inv())*(C.T*PP-GL*QQ))
 ll=M(s.diag(v*l,u*l,u*v)*AL[list(pp),:]);ay=M(s.diag(v*l,u*l,u*v)*AY[list(pp),:]);gy=GY[list(pp),:];gl=GL0[list(pp),:]
 Z=M((J.T*XX-E.T*PP).col_join(-u*v*l*Ax*XX-ll*QQ+ay).col_join(Bk*PP-Bx*XX+B0).col_join(GK0*PP-Gx*XX-gl*QQ+gy))
 eq=[]
 for x0 in [*E1,*E2,Ez,*Z]:
  z0=old.reduce(x0)[1]
  if z0 and z0 not in eq:eq.append(z0)
 gg=s.groebner(list(old)+eq,t,u,v,l,a,b,w,domain='QQ',order='grevlex');print(sig,'nonzero tests',list(map(str,eq)),'result',list(gg),flush=True);O[sig]={'new':list(map(str,eq)),'basis':list(map(str,gg))};Path('C-FMM-631-repeatP-W4-swapped-same-plane.json').write_text(json.dumps(O,indent=2))
