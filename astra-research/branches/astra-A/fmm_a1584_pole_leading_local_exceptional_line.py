"""Exact balanced factorization along the only surviving tangent through the pure pole."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 X=sp.symbols('p q r');lam=sp.symbols('z');L=sp.eye(9)[:,8]
 dirs=[sp.Matrix(x)for x in [[0,1,-1,-1,0,0,0,1,0],[0,0,-1,1,1,1,0,0,0],[-1,1,0,0,1,0,1,0,0]]]
 old=json.loads(Path('FMM-A1582-single-aligned-full-balanced-tangent-result.json').read_text())
 samples=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 R={}
 for d in samples:
    h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for k in range(9)]
    def mat(f):return sum((z*m for z,m in zip(f,M)),sp.zeros(9))
    G=mat(d['f']).inv();A,B,C=[mat(d[k])*G for k in ('u','v','w')]
    K=sum((k*V for k,V in zip(X,[A*B-B*A,B*C-C*B,C*A-A*C])),sp.zeros(9)).extract(d['rows'],d['cols'])
    k0=K.det(method='domain-ge')
    def F2(E):
      P=(X[1]*(B*E-E*B)+X[2]*(E*A-A*E)).extract(d['rows'],d['cols'])
      return sp.Poly(((K+P).det(method='domain-ge')+(K-P).det(method='domain-ge')-2*k0)/2,*X).as_expr()
    v0=F2(L*L.T*G)
    lines=[sp.Poly(s,*X).monic()for s in d['factored']]
    for rev in (0,1):
       a=axes[rev+1];v=dirs[a]
       E= v*L.T if rev==0 else L*v.T
       plus=F2((L*L.T+E)*G);minus=F2((L*L.T-E)*G)
       F=sp.Poly(v0+lam*(plus-minus)/2+lam**2*(plus+minus-2*v0)/2,*X,lam,domain=sp.QQ)
       scalar,ff=sp.factor_list(F.as_expr(),*X,lam)
       bins=[];polys=[]
       for q,e in ff:
          assert e==1
          S=sp.Poly(q.subs(lam,0),*X)
          deg=S.total_degree()
          assert deg==sp.Poly(q,*X).total_degree() or sp.Poly(q,*X).total_degree()==deg
          if deg==0:continue
          loc=[j for j,t in enumerate(lines)if not S%t]
          assert len(loc)==deg and S.monic()==sp.prod(lines[j]for j in loc)
          polys.append(dict(poly=str(q),deg=deg,base_factors=loc));bins.append(loc)
       assert sorted(j for group in bins for j in group)==list(range(8))
       groups=[I for I in it.combinations(range(8),4)if 0 in I and all(all(j in I for j in B)or all(j not in I for j in B)for B in bins)]
       print(h,a,bins,len(groups),flush=True)
       R.setdefault(str(a),[]).append(dict(held=h,target=a,base_direction=list(map(int,v)),scalar=str(scalar),factors=polys,balanced_cut_lists=groups))
 for a,S in R.items():
    pairs={(tuple(x),tuple(y))for x in S[0]['balanced_cut_lists']for y in S[1]['balanced_cut_lists']}
    T=old['combined'][a]['bad']
    assert all(r==7 for _,_,r in T)
    assert pairs=={(tuple(x),tuple(y))for x,y,_ in T}
    print('target',a,'partitions lifting entire line',len(pairs),flush=True)
 with Path('FMM-A1584-pole-leading-local-exceptional-line-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
