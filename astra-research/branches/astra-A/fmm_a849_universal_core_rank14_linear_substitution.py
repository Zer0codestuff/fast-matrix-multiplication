"""Seven substitutions plus a seven-dimensional surviving flattening of the active packet."""
import itertools,json,math
from fractions import Fraction
import sympy as sp
F=json.load(open('FMM-A847-lowrank-locus-mod-rankone.json'))
Z=sp.Matrix(F['rankone_span'])
P=next(q for q in F['results'][2]['components'] if Z.col_join(sp.Matrix(q)).rank()==11)
Q0=[L[0]for L in F['results'][0]['components']]
r=open('FMM-A841-ternary-atlas-free-rank13-input.txt').read().splitlines();d,e,f,n=map(int,r[0].split());T=[list(map(int,l.split()))for l in r[1:]]
def M(w):
 B=sp.zeros(d,e)
 for t in T:B+=sum(sp.Rational(a)*b for a,b in zip(w,t[d+e:]))*sp.Matrix(t[:d])*sp.Matrix([t[d:d+e]])
 return B
def primitive(V):
 W=[int(x)for x in V];h=math.gcd(*W);assert h
 if next(x for x in W if x)<0:h=-h
 return sp.Matrix([x//h for x in W])
def det_minor(A,k):
 rows,cols=A.T.rref()[1],A.rref()[1]
 if len(rows)<k:return None
 B=A.extract(rows[:k],cols[:k]);z=int(B.det());assert z
 return dict(rows=rows[:k],columns=cols[:k],det=z)
def primes(x):return sorted(sp.factorint(abs(int(x))))
I=[M(w)for w in P];assert len(I)==4
B0=sp.Matrix.hstack(*I);VV0=sp.Matrix.hstack(*(primitive(v)for v in B0.columnspace()));assert VV0.cols==3
B1=sp.Matrix.vstack(*I);W=det_minor(B1,8);assert W
V=[];W1=[]
for q in Q0:
 A=M(q);assert A.rank()==1
 c=next(i for i in range(A.cols)if any(A[:,i]));u=primitive(A[:,c])
 i=next(i for i in range(A.rows)if u[i]);v=A[i,:]/u[i]
 assert all(z.q==1 for z in v) and A==u*v
 V.append(u);W1.append(v)
H=sp.Matrix(P+Q0);h=int(H.det());assert h
R=det_minor(sp.Matrix.hstack(*V),7)
assert R and len(V)==7
opts=[]
for j in range(len(V)):
 A=sp.Matrix.hstack(VV0,*[x for i,x in enumerate(V)if i!=j])
 s=int(A.det());w=math.gcd(*[int(x)for x in W1[j]])
 if not s:continue
 p=sorted(set(primes(s)+primes(w)))
 opts.append(dict(drop=j,det=s,w_gcd=w,primes=p))
assert opts
J=min(opts,key=lambda x:(len(set(x['primes'])-{2}),len(x['primes']),abs(x['det'])))
E=sorted(set(primes(h)+primes(W['det'])+primes(R['det'])+J['primes']))
print('Core rank >= 7 + 7 = 14 outside characteristics',E,
      'contraction basis det',h,'inner W flatten minor',W['det'],
      'outer V minor',R['det'],'kill-6 V direct sum determinant',J['det'],
      'nonzero killed W factor gcd',J['w_gcd'],flush=True)
with open('FMM-A849-universal-core-rank14-linear-substitution.json','x')as file:
 json.dump(dict(packet=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component'],
   high_rank_compression_coefficients=P,rankone_coefficients=Q0,dual_basis_det=h,inner_w_minor=W,outer_v_minor=R,
   inner_v_basis=VV0.tolist(),outer_v_factors=[list(v)for v in V],outer_w_factors=[list(w)for w in W1],
   choices=opts,choice=J,exceptional_characteristics=E),file,indent=2,default=str);file.write('\n')
