"""Finite field multiplication matrices on quotient of the stable Macaulay slice."""
from pathlib import Path
import itertools as it,json,sys
import sympy as sp
from flint import nmod_mat as Mat
p=1009
def main(i,j):
 path=Path(f'FMM-A1668-ranktwo-minor-polynomial-ideal-pilot-{i}-{j}-clean.json')
 data=json.loads(path.read_bytes());V=[[ (tuple(t),a) for t,a in zip(data['cols'],r)if a]for r in data['bank']]
 deg=data['maxdeg'];z=5
 def mon(d):return [tuple(t.count(j)for j in range(z))for k in range(d+1)for t in it.combinations_with_replacement(range(z),k)]
 # descending degree makes low monomials the standard normal form coordinates
 L=list(reversed(mon(deg+1)));n=len(L);loc={m:i for i,m in enumerate(L)}
 A=[]
 for s in mon(1):
  for v in V:
   r=[0]*n
   for m,a in v:r[loc[tuple(i+j for i,j in zip(s,m))]]=a
   A.append(r)
 Q,k=Mat(A,p).rref();piv=[next(j for j in range(n)if Q[i,j])for i in range(k)]
 B=[j for j in range(n)if j not in piv];BM=[L[j]for j in B]
 if not B:print('unit');return
 if any(sum(v)>deg for v in BM):print('not stable',len(B),max(map(sum,BM)));return
 def rep(j):
    return [(-int(Q[piv.index(j),a])%p if j in piv else int(j==a))for a in B]
 E=[]
 for i in range(z):
    C=[rep(loc[tuple(a+int(i==j)for j,a in enumerate(v))])for v in BM]
    E.append(Mat(C,p).transpose())
 assert all(A*B==B*A for A,B in it.combinations(E,2))
 # Sympy factorizes univariate charpolys over this finite field.
 x=sp.symbols('x');spec=[]
 for M in E:
    P=sp.Poly.from_list(list(map(int,M.charpoly().coeffs()))[::-1],x,modulus=p)
    f=P.factor_list()[1]
    spec.append([(str(v.as_expr()),e)for v,e in f])
 print(data['i'],data['j'],'len',len(B),'charpolys',spec,flush=True)
 with Path(f'FMM-A1669-ranktwo-patch-multiplication-scout-{data["i"]}-{data["j"]}.json').open('x')as file:json.dump(dict(size=len(B),mons=BM,spectra=spec),file)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
