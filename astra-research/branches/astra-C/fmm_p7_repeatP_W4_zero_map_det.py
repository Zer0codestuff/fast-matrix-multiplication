"""Conditional determinant test when the graph map psi is zero, phi invertible and L swapped."""
from pathlib import Path
import sympy as s,json
H=Path('fmm_p7_repeatP_W4_mixed_cross_observation.py').read_text();exec(H[:H.index('O={}\nfor ph')])
x,y,z=s.symbols('x y z');a,b,q=s.symbols('a b q');DF=s.QQ.frac_field(x,y,z,a,b,q)
def r(z0):
 n,d=s.fraction(s.cancel(z0));wp0=s.Poly(w*w+w+1,w,domain=DF);return (s.Poly(n,w,domain=DF)*s.Poly(d,w,domain=DF).invert(wp0)).rem(wp0).as_expr().expand()
out={}
for ph in range(3):
 L=mat(s.Matrix([[1,0],[0,1],[0,-w**ph],[-w**(-ph),0]]));LC=L.applyfunc(lambda z0:z0*z0);MY=mat((L.T*H.T).col_join(LC.T).inv()[:,2:]);GL=mat(L.T*H*L);VL=mat((-MY.T*H.T*L).col_join(s.zeros(1,2)));Gl=cent(W,VL)
 d0=[];ref=x*x-(s.Matrix([[y,z]])*GL*s.Matrix([y,z]))[0]/2;forms=[x+Gl[i,0]*y+Gl[i,1]*z for i in range(3)];dif=r(a*forms[0]*forms[1]+b*forms[0]*forms[2]+q*forms[1]*forms[2]-ref);eq=list(dict.fromkeys(r(s.Poly(dif,x,y,z).coeff_monomial(i)) for i in [x*x,x*y,x*z,y*y,y*z,z*z]))
 G=s.groebner(eq+[w*w+w+1],a,b,q,w,domain='QQ');print(ph,'GL',GL,'G',Gl,'basis',list(G),flush=True);out[str(ph)]={'gram':str(GL),'gL':str(Gl),'equations':list(map(str,eq)),'basis':list(map(str,G))}
Path('C-FMM-629-repeatP-W4-zero-map-det.json').write_text(json.dumps(out,indent=2))
