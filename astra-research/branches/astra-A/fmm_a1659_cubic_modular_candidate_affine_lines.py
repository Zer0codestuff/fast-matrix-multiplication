"""Finite-field scout for exact small candidate rays; not itself a characteristic-zero claim."""
from pathlib import Path
import json,itertools as it, sympy as sp
from flint import nmod_mat as M
p=1009
R=[]
for path in sorted(Path().glob('FMM-A1657-both-reservation-charts-cubic-ideal-*.json')):
 D=json.loads(path.read_bytes());n=len(D['bank'])
 if n==84:continue
 K=D['bank'];order=list(range(7,84))+list(range(1,7))+[0]
 B,r=M([[v[i]for i in order]for v in K],p).rref()
 lin=[[int(B[i,j])for j in range(77,84)]for i in range(r)if not any(B[i,j]for j in range(77))]
 Q=[row[:6]+[(-row[-1])%p]for row in lin]
 A,k=M(Q,p).rref()
 cols=[next(j for j in range(7)if A[i,j])for i in range(k)]
 if len(cols)!=5 or cols[-1]>=6:print('unsupported',D['i'],n,cols);continue
 rem=next(j for j in range(6)if j not in cols)
 a=[int(A[cols.index(j),6])if j in cols else 0 for j in range(6)]
 b=[-int(A[cols.index(j),rem])%p if j in cols else int(j==rem) for j in range(6)]
 x=sp.symbols('y')
 lines=[a+b*x for a,b in zip(a,b)]
 powers=[[1,l,l*l,l*l*l]for l in lines]
 polys=[]
 for row in K:
    d=sp.Poly(sum(a*sp.prod(powers[j][i]for j,i in enumerate(t))for t,a in zip(D['cols'],row)if a),x,modulus=p)
    if d:polys.append(d)
 assert polys
 gcd=polys[0]
 for d in polys[1:]:gcd=sp.gcd(gcd,d)
 roots=[i for i in range(p)if gcd.eval(i)==0]
 def sig(z):return z if z<p//2 else z-p
 T=[]
 for u in roots:
   z=[(a+b*u)%p for a,b in zip(a,b)]
   ray=[sum(a*v for a,v in zip(row,[1]+z))%p for row in D['affine_mod_basis']]
   T.append(dict(free=u,affine=[sig(z)for z in z],physical=[sig(z)for z in ray]))
 out=dict(i=D['i'],affine_line=[a,b],gcd=str(gcd.as_expr()),candidates=T)
 print(out,flush=True);R.append(out)
with Path('FMM-A1659-cubic-modular-candidate-affine-lines.json').open('x')as file:json.dump(R,file,indent=2)
