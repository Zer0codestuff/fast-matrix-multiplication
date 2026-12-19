"""Certify augmented relative pair rank on all exceptional planes of A276."""
from pathlib import Path
from itertools import product
import argparse,json,time,sympy as s
from collections import Counter


def compact(M):return sorted({tuple(r) for r in M if any(r)},key=lambda q:sum(bool(t) for t in q))
def symbolic_unit_elimination(M):
 J=0;ops=[];M=compact(M);xyz=s.symbols('x y z')
 while M and len(M[0]):
    z=[(sum(bool(u) for u in w),i,j) for i,w in enumerate(M) for j,t in enumerate(w) if t.is_Rational and t]
    addition=None
    if not z:
       for j in range(len(M[0])):
          P=[s.Poly(r[j],*xyz).as_dict() for r in M];I=sorted({w for v in P for w in v}|{(0,0,0)})
          T=s.Matrix([[v.get(a,0) for v in P]+[int(a==(0,0,0))] for a in I]);H,K=T.rref()
          if K and K[-1]==len(M):continue
          L=[0]*len(M)
          for i,b in enumerate(K):L[b]=H[i,len(M)]
          i=next(i for i,t in enumerate(L) if t);M[i]=tuple(s.expand(sum(w*v for w,v in zip(L,r))) for r in zip(*M));assert M[i][j]==1
          addition=[[l,str(v)] for l,v in enumerate(L) if v];z=[(0,i,j)];break
    if not z:break
    _,i,j=min(z);w=M.pop(i);x=w[j];r0=[t/x for k,t in enumerate(w) if k!=j];L=[]
    for r in M:
       v=r[j];z=tuple(s.expand(t-v*t0) if v and t0 else t for t,t0 in zip((t for k,t in enumerate(r) if k!=j),r0));L.append(z)
    J+=1;ops.append((i,j,str(x),addition));M=compact(L)
 return J,M,ops

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());V=[];start=time.monotonic();xyz=s.symbols('x y z');L=dict(zip('xyz',xyz));N=[]
 for G in Z['maximal_exact_affine_branches']:
    for J in G['projections']:
       f=J.get('symbolic_matrix');
       if f is None:continue
       X=json.loads(Path(f).read_bytes());M=[[s.sympify(v,locals=L) for v in q] for q in X['matrix']]+[[s.sympify(v,locals=L) for v in q] for _,q in X['quotient']];D=s.sympify(X['determinant'],locals=L);Q=[];n=len(M[0]);
       for factor,e in s.factor_list(D)[1]:
          T=sorted(factor.free_symbols,key=str);assert s.Poly(factor,*T).total_degree()==1;p0=T[-1];t=s.solve(factor,p0)[0];F={p0:t};B=[[s.expand(q.subs(F)) for q in w] for w in M];k,B,path=symbolic_unit_elimination(B);
          ob=dict(factor=str(factor),substitution=[str(p0),str(t)],constant_pivots=k,columns=n,exhaustive_unit_rank_certified=k==n,pivots=path,remaining_rows=[[str(x) for x in r] for r in B]);Q.append(ob)
          print(dict(file=f,factor=str(factor),n=n,constant_pivots=k,remaining=len(B),elapsed=time.monotonic()-start),flush=True)
       V.append(dict(file=f,factors=Q))
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),cases=V,all_planes_certified=all(w['exhaustive_unit_rank_certified'] for X in V for w in X['factors']),scope='If all_planes_certified, every exact affine point in the classified fixed-V slice has full pair-column rank. Elementary row operations use only everywhere-nonzero rational constant pivots, including constant rational row combinations that create a unit; all exceptional determinant hyperplanes are exhausted.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
