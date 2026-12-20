"""Both classes of rational separable poles, with simultaneous A/B/C primitives."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from math import comb
from flint import fmpq,fmpq_poly,fmpq_mat
from F353_orly74_nonlinear_arc_all_rational_endpoints import det,primitive
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F175_r45_independent_receiver_atlas import p
import time,sys,json
zero=fmpq_poly()
def lowest(V,axis,pole):
 for h in range(60):
    Q=[]
    for U in V:
       w=fmpq_poly()
       for i,j,c in U:
          (a,b)=(i,j)if axis==0 else (j,i)
          if a>=h:w[b]+=c*comb(a,h)*pole**(a-h)
       Q.append(w)
    if any(Q):return primitive(Q),h
 raise ValueError('zero factor')
def run(path):
 t0=time.perf_counter();J=json.loads((p/path).read_text());assert J['exact'] and J['full_A_B_C']
 q,T=get(J['source']);n=len(T);D=[len(U)for U in T[0]]
 P=[list(map(lambda x:(x[0],x[1],fmpq(x[2])),U))for U in J['numerators']]
 H=[(i,j,fmpq(w))for i,j,w in J['denominator']]
 # The denominator in this fixture is a product of its two restrictions (constant 1).
 E=[fmpq_poly(),fmpq_poly()]
 for i,j,w in H:
    if j==0:E[0][i]=w
    if i==0:E[1][j]=w
 assert E[0][0]==E[1][0]==1
 assert {(i,j):w*v for i,w in enumerate(E[0].coeffs())for j,v in enumerate(E[1].coeffs())if w and v}=={(i,j):w for i,j,w in H}
 goal=[fmpq_mat([[sum(U[(k+1)%3][i]*U[(k+2)%3][j]*U[k][l]for U in T)for l in range(D[k])]for i,j in product(range(D[(k+1)%3]),range(D[(k+2)%3]))])for k in range(3)]
 dest=p/(path.replace('F375-','F379-',1).replace('.json','-POLES.json'))
 out=[]
 for axis in (0,1):
  for z0,e in E[axis].roots():
   V=[];ord_hist=[];offset=0
   for d in D:
      W=[];hist=Counter()
      for g in range(n):
          X,h=lowest(P[offset+g*d:offset+(g+1)*d],axis,z0)
          W.append(X);hist[h]+=1
      offset+=n*d;V.append(W);ord_hist.append(hist)
   assert offset==len(P)
   R=Counter();generic_ranks=[];minors=[];augmented=[]
   for k in range(3):
      i=(k+1)%3;j=(k+2)%3
      M=[[V[i][g][u]*V[j][g][v]for g in range(n)]for u,v in product(range(D[i]),range(D[j]))]
      # First find a maximal independent dyad minor in sampled specializations.
      S=max(((fmpq_mat([[z(w)for z in U]for U in M]).rank(),w)for w in range(2,7)))[1]
      X=fmpq_mat([[w(S)for w in U]for U in M]);ic=ys(X);ir=ys(cols(X,ic).transpose())
      Y=det([[M[i][j]for j in ic]for i in ir]);assert Y and Y(S)
      # Prove these columns remain a complete basis generically by solving
      # symbolic elimination on all rows, with exact division by pivots.
      U=[M[i][:]for i in ir]+[M[i][:]for i in range(len(M))if i not in set(ir)]
      for u,jj in enumerate(ic):
        pivot=U[u][jj]
        if not pivot:
           v=next(w for w in range(u,len(ir))if U[w][jj]);U[u],U[v]=U[v],U[u];pivot=U[u][jj]
        for j in range(u+1,len(U)):
           y=U[j][jj]
           if not y:continue
           U[j]=primitive([pivot*a-y*b for a,b in zip(U[j],U[u],strict=True)])if any(pivot*a-y*b for a,b in zip(U[j],U[u],strict=True))else [zero]*n
      assert not any(w for v in U[len(ic):]for w in v)
      for x,k0 in Y.roots():R[x]+=1
      generic_ranks.append(len(ic));minors.append([str(w)for w in Y.coeffs()])
      A=cols(X,ic);T0=A*rows(A,ir).inv()*rows(goal[k],ir)
      if T0!=goal[k]:
          u,v=next((u,v)for u in range(len(M))for v in range(goal[k].ncols())if T0[u,v]!=goal[k][u,v])
          delta=det([[M[i][j]for j in ic]+[fmpq_poly([goal[k][i,v]])]for i in [*ir,u]])
          assert delta and delta(S)
          for x,e in delta.roots():R[x]+=1
          augmented.append([str(w)for w in delta.coeffs()])
      else:
          R[fmpq(S)]+=1
          augmented.append(None)
   for k,d in enumerate(D):
      for U,W in combinations(V[k],2):
         F=zero
         for i,j in combinations(range(d),2):
            h=U[i]*W[j]-U[j]*W[i]
            if h:F=F.gcd(h)if F else h
            if F and F.degree()==0:break
         if F:
            for z,k0 in F.roots():R[z]+=1
   ans=[];arch=[];best=n
   for s in [*sorted(set(R)|{fmpq(0),fmpq(1),fmpq(-1),fmpq(2)}),None]:
       L=[[[w(s)for w in U]if s is not None else [w[max(z.degree()for z in U)]for w in U]for U in W]for W in V]
       rr=[]
       for k in range(3):
          i=(k+1)%3;j=(k+2)%3
          P0=fmpq_mat([[L[i][g][u]*L[j][g][v]for g in range(n)]for u,v in product(range(D[i]),range(D[j]))])
          G=ys(P0);M=cols(P0,G);I=ys(M.transpose());B=rows(M,I).inv()*rows(goal[k],I)
          if M*B!=goal[k]:rr.append([None,len(G)]);continue
          X=[]
          for g,U in zip(G,B.tolist(),strict=True):
              Y=[L[j][g]for j in range(3)];Y[k]=U;X.append(Y)
          X,_=merge(X);rr.append([len(X),len(G)])
          if len(X)<best:
             best=len(X);f=f'2x6x8_m{best}_Q_F379-mixed-pole-{len(out)}-{len(arch)}.txt.gz'
             sha=put_exact(q,X,f);arch.append([f,sha,str(s),k]);print('FOUND',arch[-1],time.perf_counter()-t0,flush=True)
       ans.append([str(s),*rr])
   # Generic target membership is tested separately by looking at an
   # augmented rank at symbolic generic samples and re-solving all axes
   # at every listed candidate; sample failures establish generic
   # incompatibility but exceptional full-rank target-membership points
   # may still occur between roots of the dyad minor. Mark this scope.
   r=dict(axis=axis,pole=str(z0),orders=ord_hist,dyad_ranks=generic_ranks,dyad_rank_minor_coefficients=minors,augmented_minor_coefficients=augmented,tested=ans,best=best,archives=arch)
   out.append(r)
   dest.write_text(json.dumps(dict(source=path,records=out,seconds=time.perf_counter()-t0,scope='Generic projective simple-pole components, verified symbolic dyad ranks and all rational rank-drop and pair-coalescence roots. When a sampled augmentation fails, a pinned nonzero augmented minor adds every possible rational target membership candidate; otherwise a compatible generic-rank sample is already tested.'),separators=(',',':'))+'\n')
   print({k:v for k,v in r.items()if 'coefficients'not in k},time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1])
