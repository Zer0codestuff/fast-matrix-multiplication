"""Finite mixed loop/swapped fibers from C620; Gram orientation chart and dual-conic verification."""
from pathlib import Path
from itertools import combinations
import sympy as s,json,ast
src=Path('fmm_p7_repeatP_W4_mixed_cross_observation.py').read_text();exec(src[:src.index('O={}\nfor ph')])
Gm=s.diag(1,1,-2);z=s.symbols('z');Df=s.QQ.frac_field(w)
O={};F0=json.loads(Path('C-FMM-620-repeatP-W4-mixed-cross.json').read_text())
for sig,ff in F0.items():
 ph=int(sig[0]);pp=ast.literal_eval(sig[2:]);bb=list(map(s.sympify,ff['basis']))
 ss=s.solve([r for r in bb if r!=(w*w+w+1)],(u,v,t),dict=True);assert len(ss)==1 and set(ss[0])=={u,v,t};ss=ss[0];assert all(x.free_symbols<={w} for x in ss.values())
 L=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));CL=L.applyfunc(lambda x:x*x);MY=mat((L.T*H.T).col_join(CL.T).inv()[:,2:])
 Kg=mat(K.T*H*K);Lg=mat(L.T*H*L);C=mat(K.T*H*L);GX=mat(K.T*H*MY);FY=mat(MX.T*H*L);CH=mat(MX.T*H*MY)
 JJ=mat(CH+(s.diag(ss[u],ss[v],1)*By[list(pp),:])[:2,:]);F=mat(JJ.inv());U=mat(F.T*GX.T);V=mat(F*FY);GG=mat(C-GX*F*FY);P=mat(Kg.inv()*GG);Delta=mat(Lg-GG.T*P);case={'u':str(ss[u]),'v':str(ss[v]),'Delta':str(Delta)};O[sig]=case
 if Delta==s.zeros(2,2):case['outcome']='coincident planes';print(sig,case['outcome'],flush=True);continue
 if c(Delta.det())!=0:case['outcome']='Gram rank two';print(sig,case['outcome'],flush=True);continue
 jj=next(i for i in range(2) if Delta[i,i]!=0);sq=c(-Delta[jj,jj]/2);assert sq!=0
 zz=s.Poly(z*z-sq,z,domain=Df)
 def r(x):
  a,b=s.fraction(s.cancel(x));pa=s.Poly(a,z,domain=Df).rem(zz);pb=s.Poly(b,z,domain=Df).rem(zz)
  va=s.Poly(sum(c(t)*z**k[0] for k,t in pa.terms()),z,domain=Df);vb=s.Poly(sum(c(t)*z**k[0] for k,t in pb.terms()),z,domain=Df)
  p0=(va*vb.invert(zz)).rem(zz);return sum(c(t)*z**k[0] for k,t in p0.terms()).expand()
 def rm(X):return X.applyfunc(r)
 LL=P.col_join(s.Matrix([[z*c(Delta[jj,i]/Delta[jj,jj]) for i in range(2)]]));assert rm(LL.T*Gm*LL-Lg)==s.zeros(2,2)
 MK=mat(K-MX*U);ML=mat(L-MY*V);M=rm(MK.row_join((ML[:,jj]-MK*P[:,jj])/z).row_join(MX).row_join(MY));assert rm(M[:,:3]*LL-ML)==s.zeros(4,2)
 beta=s.zeros(7,7);beta[:3,:3]=Gm;beta[3:5,5:7]=JJ;S=rm(beta-M.T*H*M)
 ZA=s.Matrix([0,0,-1,0,0,0,0]);ZB=rm(s.Matrix([LL.row_join(s.eye(3)[:,i]).det() for i in range(3)]+[0]*4))
 A=rm((M.T*CK).row_join(ZA)*WK.inv()*s.diag(-1,1,1));Bprime=rm((M.T*CL).row_join(ZB)*IW)
 VV=list(range(5));WW=[0,1,2,5,6];ii=[2,3,4];BB=rm((A[ii,:].inv()*S[ii,:]).T);assert rm(A[VV,:]*BB.T-S[VV,:])==s.zeros(5,7)
 minors=[]
 for i,j in enumerate(pp):
  a=BB[WW,i];b=Bprime[WW,j];assert any(a) and any(b)
  for k,l in combinations(range(5),2):
   d=r(a[k]*b[l]-a[l]*b[k]);d and minors.append(d)
 G=s.groebner(minors+[z*z-sq,w*w+w+1],z,w,domain='QQ');case.update({'outcome':'closed' if list(G)==[1] else 'nonunit','pivot':jj,'square':str(sq),'minors':list(map(str,minors)),'basis':list(map(str,G))})
 print(sig,case['outcome'],list(G),flush=True)
 Path('C-FMM-622-repeatP-W4-mixed-dual.json').write_text(json.dumps(O,indent=2))
Path('C-FMM-622-repeatP-W4-mixed-dual.json').write_text(json.dumps(O,indent=2))
