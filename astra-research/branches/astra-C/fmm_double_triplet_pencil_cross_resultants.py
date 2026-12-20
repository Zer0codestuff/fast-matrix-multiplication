from functools import reduce
from pathlib import Path
H=Path('fmm_double_triplet_pencil_symbolic_probe.py').read_text();i=H.index("E=[he(1,1)");exec(H[:i]);
from itertools import combinations
A=[factor(e.subs(l,0)) for e in [he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]]
B=[factor(e.diff(l)) for e in [he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0)]]
E=[cancel(A[m]*B[n]-A[n]*B[m]).as_numer_denom()[0] for m,n in combinations(range(4),2)];print('cross degrees',[Poly(e,s2,s3).total_degree() for e in E],flush=True)
M=factor_list(E[1],s2,s3)[1];print('branches',[Poly(e,s2,s3).total_degree() for e,h in M],flush=True)
for e,k in M:
 print('branch',Poly(e,s2,s3).total_degree(),flush=True)
 if Poly(e,s2,s3).total_degree()==1:
  x=solve(e,s3)[0];W=[Poly(cancel(v.subs(s3,x)).as_numer_denom()[0],s2,domain=D) for i,v in enumerate(E) if i!=1];print('linear branch gcd',factor(reduce(lambda a,b:a.gcd(b),W).as_expr()),flush=True);continue
 d0=QQ.frac_field(pp,q,s2);gst=None
 for i in [0,2,3,4,5]:
  print('resultant',i,flush=True)
  r=Poly(e,s3,domain=d0).resultant(Poly(E[i],s3,domain=d0));r=Poly(cancel(r).as_numer_denom()[0],s2,domain=D)
  print('degree',r.degree(),flush=True)
  gst=r if gst is None else gst.gcd(r);print('gcd degree',gst.degree(),flush=True)
  if gst.degree()<2:break
 print('resultant gcd',factor(gst.as_expr()),flush=True)
