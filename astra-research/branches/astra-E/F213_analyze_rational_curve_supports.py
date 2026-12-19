"""Exact derivative and group-change support of the seven nonlinear rank-63 curves."""
import json,sys,time
from pathlib import Path
from collections import defaultdict,Counter
from flint import fmpq,fmpq_poly,fmpq_mat
from F199_fixed_A_higher_order_lift import prepare
from F40_cross_group_rank_substitution import cols
from F175_r45_independent_receiver_atlas import p

def run(lift,curves):
   J,T,d,I,VV,S,gg=prepare(lift,65521);K=json.loads(Path(curves).read_text());q=tuple(J['shape']);A,B,C=d;n=len(T);off=B+C
   As=[U[0].entries()for U in T];Bs=[U[1].entries()for U in T];Cs=[U[2].entries()for U in T]
   G=defaultdict(list);S0=[]
   for i,T0 in enumerate(As):
      s=next(x for x in T0 if x);S0.append(s);G[tuple(x/s for x in T0)].append(i)
   Groups=list(G.values());rows=[];ct=Counter()
   for V in K['records']:
      if not V.get('families_verified'):continue
      D=fmpq_poly([fmpq(x)for x in V['denominator']]);BB=[]
      for U in V['B']:
         R=[fmpq(0)]*(max([i for i,w in U]+[-1])+1)
         for i,w in U:R[i]=fmpq(w)
         BB.append(fmpq_poly(R))
      j=V['tangent_id'];X=cols(VV,[j]);assert D[0]==1
      assert X.entries()==[A[1]-D[1]*A[0]for A in BB]
      assert all(BB[i*off+x][0]==w for i,S in enumerate(Bs)for x,w in enumerate(S))
      assert all(BB[i*off+B+x][0]==w for i,S in enumerate(Cs)for x,w in enumerate(S))
      D2=D*D;O=[]
      for g,U in enumerate(Groups):
         L=fmpq_poly();M=[]
         for a in range(B):
           for b in range(C):
              q0=sum((S0[i]*(BB[i*off+a]*BB[i*off+B+b]-Bs[i][a]*Cs[i][b]*D2)for i in U),fmpq_poly())
              M.append(q0)
         if not any(M):continue
         maxd=max(x.degree()for x in M)
         R=fmpq_mat([[x[r]for x in M]for r in range(maxd+1)])
         pol=all(not (x%D2) for x in M)
         O.append(dict(group=g,terms=U,numerator_rank=R.rank(),degree=maxd,is_polynomial=pol))
      Q=dict(tangent_id=j,curve_degree=max(X.degree() for X in BB),denominator=V['denominator'],nontrivial_direction_support=O,terminal=V['endpoint_scan']);rows.append(Q)
      print({**Q,'nontrivial_direction_support':[(x['group'],x['numerator_rank'])for x in O]},flush=True)
   (p/'F213-C411-SEVEN-RATIONAL-CURVE-SUPPORTS.json').write_text(json.dumps(dict(records=rows,source=J['source'],exact_derivative_replay=True,scope='Surviving per-direction polynomial-rational identities from F207, grouped rank-two move support and derivative equality against the independently certified fixed-A tangent complement. Line rank indicates dimension of numerator coefficient span for each changed group, not product rank.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
