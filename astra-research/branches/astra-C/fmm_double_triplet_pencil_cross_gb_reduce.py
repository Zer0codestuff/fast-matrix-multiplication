from pathlib import Path
H=Path('fmm_double_triplet_pencil_symbolic_probe.py').read_text();i=H.index("E=[he(1,1)");exec(H[:i]);
S=Path('C-FMM-741-cross-gb.log').read_text().split('cross GB ')[1];J=sympify(S,locals={str(x):x for x in [pp,q,s2,s3]});
for g in J:
 print('lm',Poly(g,s2,s3,domain=D).LM(order='grevlex'),'factored',factor(g),flush=True)
J=groebner(J,s2,s3,domain=D,order='grevlex');
for j,e in enumerate([he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]):
 A=factor(e.subs(l,0));B=factor(e.diff(l));print('probe',j,'A/B rem',flush=True)
 for x in [A,B]:print(' ',factor(J.reduce(x)[1]),flush=True)
 # saturation if A,B both nonzero only. Aim show with raw cubic plus physical no generic sol.
 h0=cancel((-A/B)**2);E=cancel(prod(s)+h0*prod(T)).as_numer_denom()[0];R=J.reduce(E)[1];print('degree residual product',Poly(R,s2,s3).total_degree(),flush=True)
 G=groebner([*J,R],s2,s3,domain=D,order='grevlex',method='f5b');print('GB plus product',list(G),flush=True)
 if j==0:break
