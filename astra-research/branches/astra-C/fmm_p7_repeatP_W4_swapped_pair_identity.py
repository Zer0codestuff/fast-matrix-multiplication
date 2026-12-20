"""Both swapped: absolute P-factor identity on R×R and Gram orientation, no square roots."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,ast
src=Path('fmm_p7_repeatP_W4_swapped_cross_observation.py').read_text();exec(src[:src.index('O={}\nfor ph')])
a,b=s.symbols('a b');D2=s.QQ.frac_field(u,v,l,a,b);wp2=s.Poly(w*w+w+1,w,domain=D2)
def pc(z):return s.Poly(s.expand(z),w,domain=D2).rem(wp2).as_expr().expand()
def M(X):return X.applyfunc(pc)
O={};F0=json.loads(Path('C-FMM-624-repeatP-W4-swapped-combined.json').read_text())
for sig,d0 in F0.items():
 ph=int(sig[0]);pp=ast.literal_eval(sig[2:]);LL=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));CL=LL.applyfunc(lambda x:x*x);MY=mat((LL.T*H.T).col_join(CL.T).inv()[:,2:])
 GK=mat(K.T*H*K);GL=mat(LL.T*H*LL);C=mat(K.T*H*LL);E=mat(K.T*H*MY);F=mat(MX.T*H*LL);CH=mat(MX.T*H*MY)
 J=mat(CH+Ax.T*s.diag(u,v,l)*By[list(pp),:]);dd=pc(J.det());JJ=M(J.adjugate());DU=M(JJ.T*E.T);DV=M(JJ*F);DG=M(dd*C-E*JJ*F);DP=M(GK.inv()*DG)
 D4=(dd*GK).row_join(DG).col_join(DG.T.row_join(dd*GL));MF=M((dd*K-MX*DU).row_join(dd*LL-MY*DV));gg=pc(GK.det());M3=DP.col_join(s.Matrix([[a,b]]));
 RA=M(MF.T*CK);RB=M(dd*MF.T*CL);ZA=s.Matrix([0,0,-gg*a,-gg*b]);ZB=M(s.Matrix([gg*M3.row_join(s.eye(3)[:,i]).det() for i in range(2)]+[0,0]))
 X=M(RA.row_join(ZA)*IW);Y=M(RB.row_join(ZB)*IW[:,list(pp)]*s.diag(u,v,l));Res=M(dd**2*D4-dd*MF.T*H*MF-X*Y.T);gram=M(DP.T*GK*DP-2*gg*s.Matrix([a,b])*s.Matrix([[a,b]])-dd**2*GL)
 old=s.groebner(list(map(s.sympify,d0['basis'])),t,u,v,l,w,domain='QQ',order='grevlex')
 # Make a,b separate ambient variables for valid reductions.
 old2=s.groebner(list(old),a,b,t,u,v,l,w,domain='QQ',order='grevlex')
 es=[]
 for v0 in [*Res,*gram]:
  q=old2.reduce(v0)[1]
  if q and q not in es:es.append(q)
 print(sig,'reduced equations',len(es),flush=True)
 gg0=s.groebner(list(old2)+es,a,b,t,u,v,l,w,domain='QQ',order='grevlex')
 print(sig,'pair result',len(gg0),list(gg0) if len(gg0)<9 else 'big',flush=True)
 O[sig]={'additional_equations':list(map(str,es)),'basis':list(map(str,gg0))};Path('C-FMM-628-repeatP-W4-swapped-pair-identity.json').write_text(json.dumps(O,indent=2))
