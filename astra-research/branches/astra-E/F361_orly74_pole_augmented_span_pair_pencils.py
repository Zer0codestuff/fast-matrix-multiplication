"""Find new rank-one directions in the 74D augmented spaces of singular Orly rank-73 dyad configurations."""
from collections import Counter
from itertools import product,combinations
from random import Random
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F299_stock_268_oblique_crop_completion import canonical
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def stack(A,B):return fmpq_mat([a+b for a,b in zip(A.tolist(),B.tolist(),strict=True)])
def scout(A,B,C,L,tag):
   a,c=len(A[0]),len(C[0]);n=len(A);W=fmpq_mat([[L[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
   S=stack(W,B);O=cols(S,ys(S));r=O.ncols()
   if r!=n:return dict(tag=tag,combined_rank=r,skip=True)
   I=ys(O.transpose());J=sorted(set(range(a*c))-set(I));OI=rows(O,I).inv();N=rows(O,J)
   pr=65521;found={};seen=set();ct=Counter()
   def mp(side,V):
      U=fmpq_mat(a*c,a if side==0 else c)
      for i,j in product(range(a),range(c)):
         if side==0:U[i*c+j,i]=V[j]
         else:U[i*c+j,j]=V[i]
      g=OI*rows(U,I);return rows(U,J)-N*g,g
   def ray(side,X,Y,Ax,tag0):
      K,W=(Y,X)if side==0 else(X,Y);U=canonical(K)[0];V=canonical(W)[0];key=U,V
      if key in seen:return
      seen.add(key);found[key]=dict(A=list(map(str,U)),C=list(map(str,V)),basis_coordinates=list(map(str,Ax)),tag=tag0)
   for side,Raw in [(0,C),(1,A+L)]:
      Z=list(dict.fromkeys(canonical(V)[0]for V in Raw if any(V)));Q=[mp(side,V)for V in Z];dst=Q[0][0].ncols()
      for i,(V,M)in enumerate(Q):
         U=null(V);Y=M*U
         for x,y in zip(U.transpose().tolist(),Y.transpose().tolist(),strict=True):ray(side,Z[i],x,y,('direct',side,i))
      Qmod=[nmod_mat(A0.nrows(),A0.ncols(),[rational_mod(w,pr)for w in A0.entries()],pr)for A0,B0 in Q]
      for i,j in combinations(range(len(Z)),2):
         good=None
         for z in [1,-1,2,-2,3]:
            Q0=Qmod[i]+z*Qmod[j];R=pv(Q0.transpose())
            if len(R)==dst:good=(z,R);break
         if good is None:
            ct['exceptional continuous/mixed pencils']+=1;R=[fmpq(w)for w in [1,-1,2,-2,3]]
         else:
            t,I0=good;X=rows(Q[i][0]+t*Q[j][0],I0);M=X.inv()*rows(Q[j][0],I0);R=[t-1/u for u,m in M.charpoly().roots()if u]
         for z in R:
            if not z:continue
            X=[x+z*y for x,y in zip(Z[i],Z[j],strict=True)];N0=null(Q[i][0]+z*Q[j][0])
            G=(Q[i][1]+z*Q[j][1])*N0
            for u,v in zip(N0.transpose().tolist(),G.transpose().tolist(),strict=True):ray(side,X,u,v,('pair',side,i,j,str(z)))
         ct[f'pencils side{side}']+=1
   return dict(tag=tag,combined_rank=r,counts=ct,new_rays=list(found.values()))
def run(name,endpoint):
   X=json.loads((p/name).read_text());S=json.loads((p/endpoint).read_text());q,T=get(X['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
   O=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);goal=O*B0
   tt=time.perf_counter();R=[]
   for P in X['arc_records']:
      if not P.get('exact'):continue
      tag=P['tag'];L=next(z for z in S['records']if z['tag']==tag);V=[]
      for U in P['numerators'][:n*a]:
         Q=fmpq_poly()
         for i,w in U:Q[i]=fmpq(w)
         V.append(Q)
      W=[primitive(V[g*a:(g+1)*a])for g in range(n)]
      for t,p0,r in L['all_candidates']:
         if p0 is not None or r!=73:continue
         L0=[[u(fmpq(t))for u in V]if t!='None' else [u[max(U.degree()for U in V)]for u in V]for V in W]
         Y=scout(A,goal,C,L0,(tag,t));R.append(Y);Ct=Counter(x['tag'][0]for x in Y.get('new_rays',[]));print({k:v if k!='new_rays'else Ct for k,v in Y.items()},time.perf_counter()-tt,flush=True)
      (p/'F361-ORLY74-R73-POLE-SPAN-BOTH-FACTOR-PAIR-PENCILS.json').write_text(json.dumps(dict(records=R,source=name,seconds=time.perf_counter()-tt,
       scope='Search all projective lines among native C rays and among stock+pole A rays within augmented target+pole span. Any full generic pencil certified by an exact square minor; continuous cases sampled only.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
