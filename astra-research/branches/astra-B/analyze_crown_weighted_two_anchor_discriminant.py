from pathlib import Path
import json,time,sys
import sympy as s
def go(l0):
 l,p,h,k,x,y=s.symbols('l p h k x y')
 H=json.loads(Path('B-E35-CROWN-ORBIT-RESIDUAL-RANK1-ll-pp.json').read_bytes())
 A,B,C,D=[s.factor(s.sympify(v).subs(l,l0)) for v in H['binary_coefficients']]
 E=s.factor((B*C-A*D)**2-4*(B*D-C*C)*(A*C-B*B))
 print('discriminant factors', E,flush=True)
 a=l0+p-1
 t=(a+x+y-x*y)/(-1+x+y+a*x*y)
 Q=s.factor(E.subs({h:x+y+t,k:x*y+(x+y)*t},simultaneous=True))
 print('two anchor',Q,flush=True)
 n,d=s.fraction(Q)
 F0=s.factor_list(n);F1=s.factor_list(d)
 N=s.factor(F0[0]*F1[0]*s.prod(q for q,r in F0[1]+F1[1] if r%2))
 print('square kernel',N,flush=True)
 P=s.Poly(N,x,y,p)
 Path(f'B-E35-CROWN{l0}-WEIGHTED-TWO-ANCHOR-DISCRIMINANT.json').write_text(json.dumps(dict(width=l0,discriminant=str(E),discriminant_two_anchor=str(Q),square_class=str(N),square_class_monomials=[[list(k),int(v)]for k,v in P.terms()]),indent=2)+'\n')
if __name__=='__main__':go(int(sys.argv[1]))
