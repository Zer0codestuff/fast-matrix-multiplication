"""Balanced bidegrees of saturated commutator determinant outside a ternary common plane."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import nmod_mpoly_ctx,nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def det(A,ctx):
 n=len(A);D={0:ctx.constant(1)}
 for i in range(n):
    S={}
    for m,v in D.items():
       for j in range(n):
         b=1<<j
         if m&b or not A[i][j]:continue
         q=m|b;v0=v*A[i][j]
         if (m>>(j+1)).bit_count()%2:v0=-v0
         S[q]=S[q]+v0 if q in S else v0
    D={k:v for k,v in S.items()if v}
 return D.get((1<<n)-1,ctx.constant(0))
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(632184657)
 C=nmod_mpoly_ctx.get(('x0','x1','x2','y0','y1','y2'),p);X=C.gens()
 R=[]
 for J in json.loads(Path('FMM-A1628-double-L-exact-global-commutator-flag.json').read_text()):
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[nmod_mat([[int(H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))%p for j in range(n)]for i in range(n)],p)for k in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),nmod_mat(n,n,p))
  N=con(J['f']);G=N.inv();A,B=[con(J[k])*G for k in ('u','v')];K=A*B-B*A
  cs=piv(K);rs=piv(nmod_mat([[int(K[j,i])for j in range(n)]for i in cs],p));assert len(cs)==len(rs)==6
  hist=co.Counter();hit=None
  for t in range(10):
    choices=[[[rr.randint(-2,2)for _ in range(9)]for _ in range(3)]for _ in range(2)]
    U,V=[[con(x)*G for x in z]for z in choices]
    T={(i,j):A*B-B*A for (i,A),(j,B)in it.product(enumerate(U),enumerate(V))}
    P0=[[sum(int(T[i,j][r,c])*X[i]*X[j+3]for i,j in it.product(range(3),repeat=2))for c in cs]for r in rs]
    q=det(P0,C)
    if not q:continue
    D=q.factor()[1];degs=[];sums={(0,0)}
    for f,m in D:
       d=next(iter(f.to_dict()));deg=(int(sum(d[:3])),int(sum(d[3:])));assert all((sum(z[:3]),sum(z[3:]))==deg for z in f.to_dict())
       for _ in range(m):
          degs.append(deg);sums|={(a+deg[0],b+deg[1])for a,b in sums}
    hist[tuple(sorted(degs))]+=1
    print(h,t,'monomials',len(q.to_dict()),'degrees',degs,'balanced',(3,3)in sums,flush=True)
    if (3,3)not in sums:
        hit=dict(subspaces=choices,polynomial=str(q),factors=[(str(f),m)for f,m in D]);break
  R.append(dict(h=h,rows=rs,cols=cs,hist=[[k,v]for k,v in hist.items()],hit=hit))
 with Path('FMM-A1631-double-L-full-wedge-balanced-bidegree-replay.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
