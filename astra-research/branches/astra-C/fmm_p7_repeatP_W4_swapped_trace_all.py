"""Both swapped: reconstruct true R×X×Y block on both kernel projections, test trace and Gram."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,ast
src=Path('fmm_p7_repeatP_W4_swapped_cross_observation.py').read_text();exec(src[:src.index('O={}\nfor ph')])
O={};F0=json.loads(Path('C-FMM-628-repeatP-W4-swapped-pair-identity.json').read_text());a,b=s.symbols('a b');D0=s.QQ.frac_field(u,v,l,a,b);p0=s.Poly(w*w+w+1,w,domain=D0)
def pc(x):return s.Poly(s.expand(x),w,domain=D0).rem(p0).as_expr().expand()
def M(X):return X.applyfunc(pc)
for sig,d0 in F0.items():
 raw=list(map(s.sympify,d0['basis']))
 if raw==[1]:continue
 old=s.groebner(raw,a,b,t,u,v,l,w,domain='QQ',order='grevlex')
 ph=int(sig[0]);pp=ast.literal_eval(sig[2:]);LL=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));CL=LL.applyfunc(lambda x:x*x);MY=mat((LL.T*H.T).col_join(CL.T).inv()[:,2:])
 GK=mat(K.T*H*K);GL=mat(LL.T*H*LL);C=mat(K.T*H*LL);E=mat(K.T*H*MY);F=mat(MX.T*H*LL);CH=mat(MX.T*H*MY)
 lam=s.diag(u,v,l);lamI=s.diag(v*l,u*l,u*v);lm=u*v*l
 AY=mat(s.Matrix([[w**(2*i),-1] for i in range(3)]));GY=mat(s.Matrix([[-2*w**i/3,-2*w**(2*i)/3] for i in range(3)]));AL=mat(W*(-MY.T*H.T*LL).col_join(s.zeros(1,2)));GL0=cent(W,mat((-MY.T*H.T*LL).col_join(s.zeros(1,2))));
 B0=lam*By[list(pp),:];A0=lamI*AY[list(pp),:];AX0=Gx;AY0=GY[list(pp),:]
 J=M(CH+Ax.T*B0);detJ=pc(J.det());JJ=M(J.adjugate());DU=M(JJ.T*E.T);DV=M(JJ*F);DG=M(detJ*C-E*JJ*F)
 MR=M((detJ*K-MX*DU).row_join(detJ*LL-MY*DV));
 Af=M((-lm*Ax*DU).row_join(lamI*AL[list(pp),:]*detJ-A0*DV))
 Bf=M((Bk*detJ-Bx*DU).row_join(-B0*DV))
 Gf=M((GK0*detJ-Gx*DU).row_join(GL0[list(pp),:]*detJ-AY0*DV))
 U=[]
 for j in range(4):
  Wr=M(MX.T*s.diag(*list(MR[:,j]))*MY*lm+Bx.T*s.diag(*list(Af[:,j]))*AY0+Ax.T*s.diag(*list(Gf[:,j]))*B0*lm+AX0.T*s.diag(*list(Bf[:,j]))*A0)
  V=(Wr*JJ).applyfunc(lambda q0:old.reduce(pc(q0))[1]);U.append(V)
 D4=(detJ*GK).row_join(DG).col_join(DG.T.row_join(detJ*GL))
 ee=[]
 for r0 in [s.trace(U[j]) for j in range(4)] + [s.trace(U[i]*U[j])-lm*lm*detJ**3*D4[i,j] for i,j in product(range(4),repeat=2) if i<=j]:
  v0=old.reduce(pc(r0))[1]
  if v0 and v0 not in ee:ee.append(v0)
 G=s.groebner(list(old)+ee,a,b,t,u,v,l,w,domain='QQ',order='grevlex')
 print(sig,'trace/Gram tests',list(map(str,ee)),'result',list(G),flush=True);O[sig]={'additional_equations':list(map(str,ee)),'basis':list(map(str,G))};Path('C-FMM-632-repeatP-W4-swapped-trace-all.json').write_text(json.dumps(O,indent=2))
