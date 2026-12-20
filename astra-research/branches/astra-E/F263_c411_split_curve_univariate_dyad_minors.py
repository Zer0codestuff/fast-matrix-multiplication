"""Enumerate every possible regular rational-parameter one-leg rank drop on exact splitting curves."""
from collections import Counter
import json,time,sys
from itertools import product
from flint import fmpq_poly,fmpq,nmod_mat
from F243_pair_splitting_branch_arc_scout import prepare
from F40_cross_group_rank_substitution import cols,rows,ys
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p

def poly(U):
  if not U:return fmpq_poly()
  P=[fmpq(0)]*(max(i for i,w in U)+1)
  for i,w in U:P[i]=fmpq(w)
  return fmpq_poly(P)
def normalize(V):
  g=fmpq_poly()
  for a in V:
     if a:g=g.gcd(a)
  assert g
  return [a//g for a in V]
def det(M):
  M=[r[:]for r in M];n=len(M);sg=1;q=fmpq_poly([1])
  for j in range(n-1):
     _,i=min(((M[i][j].degree(),i)for i in range(j,n)if M[i][j]),default=(0,-1))
     if i==-1:return fmpq_poly()
     if i!=j:M[i],M[j]=M[j],M[i];sg=-sg
     w=M[j][j]
     for i in range(j+1,n):
       b=M[i][j]
       if not b and w==q:continue
       for k in range(j+1,n):
          x=w*M[i][k]
          if b and M[j][k]:x-=b*M[j][k]
          if x:
             x,r=divmod(x,q);assert not r
          M[i][k]=x
     q=w
  return sg*M[-1][-1]

def run(lift,curves):
   tt=time.perf_counter();J,q,T,D,G,ig,Sc,base,H,V,JC,size=prepare(lift,65521);A,B,C=D;n=len(T);off=B+C
   Cur=json.load(open(curves));out=[]
   for R in Cur['records']:
      if not R.get('exact'):continue
      Q=[poly(u)for u in R['numerators']]
      DD=fmpq_poly([fmpq(w)for w in R['denominator']]);P=[]
      for g in range(n):P.append(tuple(map(normalize,[Q[g*A:(g+1)*A],Q[size+g*off:size+g*off+B],Q[size+g*off+B:size+(g+1)*off]])))
      W=[]
      for leg in range(3):
         j,k=[i for i in range(3)if i!=leg];shape=D[j]*D[k]
         Z=[[X*Y for X,Y in product(V[j],V[k])]for V in P]
         S=[[z for z in G if z]for G in Z];print('degree spread',R['probe'],leg,Counter(max(z.degree()for z in G)for G in S),flush=True)
         pr=65521;best=fmpq_poly();wh=[];done=set();factors=[]
         for a in (0,1,2,-2,3,-3,4,-4,5,-5,6):
            if not DD(a):continue
            if best and best.degree()==0:break
            X=nmod_mat(n,shape,[rational_mod(z(a),pr)if z else 0 for G in Z for z in G],pr)
            I=pv(X)
            if len(I)!=n or tuple(I)in done:continue
            done.add(tuple(I));M=[[G[i]for G in Z]for i in I];d0=det(M)
            assert d0 and d0(a)
            best=best.gcd(d0)
            Sr=[str(w)for w in d0.coeffs()];wh.append(dict(at=a,rows=I,determinant=Sr,deg=d0.degree(),gcd_deg=best.degree()))
            while best.degree()>0 and (f:=best.gcd(DD)).degree()>0:best=best//f
            factors=[[str(q0),int(e)]for q0,e in best.factor()[1]]
            if best.degree()==0:break
            if best.degree() and not any(q0.degree()==1 for q0,e in best.factor()[1]):break
         roots=[];V0=[]
         for a,w in best.roots():
            assert DD(a)
            L= [[z(a)for z in G]for G in Z]
            from flint import fmpq_mat
            Y=fmpq_mat(L);r1=Y.rank()
            # Target tensor remains exact so surviving dyad spans suffice to re-solve.
            roots.append([str(a),r1])
         W.append(dict(changing_leg=leg,minors=wh,remaining_gcd_factors=factors,remaining_rational_parameters_and_actual_rank=roots))
         print(R['probe'],leg,'minors',[(a['at'],a['deg'],a['gcd_deg'])for a in wh],'regular residual',factors,'rational roots',roots,time.perf_counter()-tt,flush=True)
      out.append(dict(probe=R['probe'],legs=W))
      (p/'F263-SPLIT-CURVE-ONE-LEG-REGULAR-EXACT-RANK.json').write_text(json.dumps(dict(records=out,source=J['source'],scope='Exact rational univariate primitive dyad minors. Every rank drop at regular t must be a root of their gcd outside original denominator; residual rational roots tested by exact full rank. No global exclusion.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
