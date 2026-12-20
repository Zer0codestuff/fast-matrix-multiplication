"""Audit algebraic identities for Case115's forced coloop and final nested core."""
from pathlib import Path
import sympy as s,json
C=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['115:1']
x,y,z,t,u,a,kappa,g,f=s.symbols('x y z t u a kappa g f');X=(x,y,z,t,u);M=sum((v*s.sympify(m) for v,m in zip(X,C['core'])),s.zeros(6,6))+a*s.sympify(C['rankone_matrices'][0])
ei=s.eye(6)[:,2];assert M[:,4]==z*ei
rows=(0,1,3);A=M[list(rows),:3];assert A*s.ones(3,1)==s.Matrix([0,x+z+t,y+u])
D0=M[[2,4,5],[3,5]];D=D0+z*s.Matrix([[f,g],[0,0],[0,0]])
F=s.Matrix([list(D.diff(v)) for v in X]);I=next(I for I in __import__("itertools").combinations(range(6),5) if s.factor(F[:,I].det()) in (f,-f));d=s.factor(F[:,I].det())
assert (M.subs({x:0,y:0,z:1,t:-g,u:0,a:-kappa*g})[list(rows),:3]-s.Matrix([[-kappa*g,(kappa+1)*g,-g],[-kappa*g,kappa*g+1,-g],[-kappa*g,kappa*g,0]])).applyfunc(s.expand)==s.zeros(3,3)
ww=s.Matrix([1,1,g,0,0,0]);pp=s.Matrix([[0,-1,1,0,0]]);N=M.subs(a,u)[:,[0,1,2,3,5]]+z*ei*s.Matrix([[0,g,-g,0,1]])-t*ww*pp;assert not any(N[0,:])
kk=N[:,1]+N[:,2];assert kk==s.eye(6)[:,1]*(z+t-u)
ss,r,p,q,B=s.symbols('s r p q B')
W=ss*N[:,0]+r*N[:,1]+p*N[:,3]+q*N[:,4]+(B-r)*kk
C0=s.Matrix([(x+u)*ss+(z+t-u)*B,x*p+(z+t)*(q+g*r),(y+u)*ss-u*r,y*p+u*q,-(x+u)*ss-x*p-u*q])
assert (W[1:,:]-C0).applyfunc(s.expand)==s.zeros(5,1)
E=(C0.subs({g:0,B:-q})[[1,2,3,4],:]).applyfunc(s.expand);w=s.symbols('w');E=E.subs(t,w-z).applyfunc(s.expand).jacobian((ss,r,p,q))
K=json.loads(Path('C-FMM-684-Ballard-case115-final-koszul.json').read_text());K0=s.sympify(K['core']);K0=K0.subs(s.Symbol('u'),u)
assert (E-K0).applyfunc(s.expand)==s.zeros(4,4),(E,K0)

Path('C-FMM-685-Ballard-case115-coloop-audit.json').write_text(json.dumps({'bottom_flatten_minor':str(d),'minor_columns':list(I),'nested_core':str(C0),'fixed_core_matches':True,'Koszul':K['koszul']['0']},indent=2))
print('bottom minor',d,'final Koszul',K['koszul']['0']['rank'],K['koszul']['0']['det'],flush=True)
