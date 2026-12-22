"""Explicit five-slot exterior packet: exact closure of mixed slices, ordinary rank test."""
from pathlib import Path
import itertools as it,json
import sympy as sp

Q=sp.Rational
def tensor(terms,n):
 return {w:sum(t*sp.prod(v[i]for v,i in zip(f,w))for t,f in terms) for w in it.product(range(n),repeat=3)}
def vec(a,b,c,s=0):return (Q(a),Q(b),Q(c),Q(s))
def test(tau,lams):
 t=tau*(1-tau);L=vec(1,0,0);d=vec(0,1,0);s=vec(0,0,0,1);u=vec(0,0,1,1)
 term=[(tau,[vec(1,1-tau,0,1)]*3),(1-tau,[vec(1,-tau,0,1)]*3)]
 for h,l in enumerate(lams):
    z=[None]*3;z[h]=u;z[(h+1)%3]=vec(l,-t,0);z[(h+2)%3]=d
    term.append((1,z))
 H=tensor(term,4)
 assert H[3,3,3]==1
 for h,l in enumerate(lams):
    a,b=(h+1)%3,(h+2)%3
    for i,j in it.product(range(3),repeat=2):
       w=[0]*3;w[h]=3;w[a]=i;w[b]=j
       assert H[tuple(w)]==L[i]*(L[j]+l*d[j]);w[a]=3
       assert H[tuple(w)]==L[j]
 T={k:v for k,v in H.items()if 3 not in k};R=[]
 J=list(it.combinations(range(3),2))
 for h in range(3):
    K=sp.zeros(9);a,b=(h+1)%3,(h+2)%3
    for w,z in T.items():
       i,j,k=w[h],w[a],w[b]
       for v in range(3):
          if v!=i:K[3*J.index(tuple(sorted((i,v))))+k,3*v+j]+=z*(1 if i<v else -1)
    R.append(dict(axis=h,rank=K.rank(),det=str(K.det())))
 return dict(tau=str(tau),lams=lams,terms=[[str(t),[list(map(str,g))for g in w]]for t,w in term],ranks=R)
R=[test(t,ls)for t in [Q(1,2),Q(1,3),Q(1,5)]for ls in ([0,0,0],[1,1,1],[1,2,3],[-1,1,-1])]
print([(r['tau'],r['lams'],[(q['rank'],q['det'])for q in r['ranks']])for r in R])
with Path('FMM-A1638-five-slot-two-common-counterpilot.json').open('x')as file:json.dump(R,file,indent=2)
