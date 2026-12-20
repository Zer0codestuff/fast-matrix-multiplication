from pathlib import Path
H=Path('fmm_double_triplet_pencil_reciprocal_linear.py').read_text();i=H.index('# r_i=');exec(H[:i]);
b,d=symbols('b d');A=A.subs({a0:1,c0:1,b0:b,d0:d});F=F.subs({a0:1,c0:1,b0:b,d0:d});G=G.subs({a0:1,c0:1,b0:b,d0:d});D0=Dsk.subs({a0:1,c0:1,b0:b,d0:d});Z0=z0.subs({a0:1,c0:1,b0:b,d0:d});K=K.subs({a0:1,c0:1,b0:b,d0:d});v=x+y

def test(V):
 J=Matrix([sum(V[(i+1)%3]*V[(i+2)%3]*F[i,k]-V[3+(i+1)%3]*V[3+(i+2)%3]*G[i,k] for i in range(3)) for k in range(3)])
 D1=factor(D0.subs(dict(zip(v,V))));Z1=factor(Z0.subs(dict(zip(v,V))));D2=factor(3*K*K*(prod(V[:3])-prod(V[3:]))-D1**2*Z1);return list(map(factor,J)),D2,D1,Z1

if eps==1:
 V=[factor((-1)**j*A[:,[i for i in range(6) if i!=j]].det(method='domain-ge')) for j in range(6)];f=gcd_list(V);V=[factor(z/f) for z in V];print('candidate',V,flush=True);J,D2,D1,Z1=test(V);print('mean',J,flush=True);print('Gram defect',D2,flush=True)
 W=Matrix.hstack(*A.subs({b:-1,d:-1}).nullspace());print('exception kernel',W,flush=True);r=symbols('r:'+str(W.cols));Y0=W*Matrix(r);SS=test(Y0);print('exception equations',[[factor(w.subs({b:-1,d:-1})) for w in z] if isinstance(z,list) else factor(z.subs({b:-1,d:-1})) for z in SS],flush=True)
else:
 for dsel in [-1,(-1+sqrt(-3))/2,(1+sqrt(-3))/2,(1-sqrt(-3))/2]:
  a0=A.subs(d,dsel).applyfunc(simplify);W=Matrix.hstack(*a0.nullspace()).applyfunc(simplify);r=symbols('r:'+str(W.cols));Y0=W*Matrix(r);SS=test(Y0);print('d',dsel,'kernel',W,flush=True);print('eq',[ [factor(w.subs(d,dsel),extension=sqrt(-3)) for w in z] if isinstance(z,list) else factor(z.subs(d,dsel),extension=sqrt(-3)) for z in SS],flush=True)
