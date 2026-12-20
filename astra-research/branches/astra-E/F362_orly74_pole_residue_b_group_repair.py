"""Simultaneous rank-preserving grouped-B eigengauges repair a missing pole slice."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from flint import fmpq,fmpq_poly,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null,rankfactor
from F315_exact_three_group_ghost_graph_intersections import lin
from F299_stock_268_oblique_crop_completion import merge,canonical
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def stack(A,B):return fmpq_mat([a+b for a,b in zip(A.tolist(),B.tolist(),strict=True)])
def diag(U):
   I=fmpq_mat(U.nrows(),U.ncols())
   for j in range(U.nrows()):I[j,j]=1
   cols0=[];vals=[]
   for a,m in U.charpoly().roots():
      V=null(U-a*I);cols0.extend(V.transpose().tolist());vals.extend([a]*V.ncols())
   if len(cols0)!=U.ncols():return None
   return fmpq_mat(cols0).transpose(),vals
def repair(A,C,goal,cap=300):
   n=len(A);a,c=len(A[0]),len(C[0]);b=goal.ncols()
   W=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);I=ys(W);r=len(I)
   if r!=73:return None,dict(rank=r)
   V=cols(W,I);S=stack(V,goal);Y=ys(S)
   delta=len(Y)-r
   if delta!=1:return None,dict(rank=r,delta=delta)
   P=cols(S,Y);R=ys(P.transpose());N=rows(P,R).inv()*rows(goal,R);D=N.tolist()[-1];j0=next(i for i,w in enumerate(D)if w)
   # For any t with residue D(t)=1 all raw diagonal weights determined by t
   # lead the same required correction up to the old span.
   rawB=[u for u in N.tolist()[:-1]]
   U=[ [x-u[j0]*z/D[j0]for x,z in zip(u,D,strict=True)]for u in rawB]
   T=defaultdict(list)
   for i,w in enumerate(U):
      z,s=canonical(w)
      if z is None:return None,dict(rank=r,delta=delta,free_slice_slot=i)
      T[z].append((i,s))
   H=[];X=[];L=[];groups=[]
   for u,J in T.items():
      U0=fmpq_mat([[A[I[j]][i]for j,w in J]for i in range(a)]);V0=fmpq_mat([[w*x for x in C[I[j]]]for j,w in J])
      M=U0*V0;P0,Q=rankfactor(M);k=P0.ncols()
      for i,j in product(range(k),repeat=2):
          X.append([P0[x,i]*Q[j,y]for x,y in product(range(a),range(c))])
      if k<len(J):L.append((u,len(J),k))
      groups.append((u,P0,Q,k))
   C0=Counter(len(J)for J in T.values());meta=dict(rank=r,delta=delta,B_groups=C0,slack_groups=len(L))
   R=fmpq_mat(X).transpose();d0=fmpq_mat([[goal[j,j0]/D[j0]]for j in range(goal.nrows())])
   l=lin(R,d0);Z=null(R);meta.update(correction_span_rank=R.rank(),whole_slice_outside_pair_span=l is None)
   if l is None:return None,meta
   sols=[l];rng=Random(362)
   for v in Z.transpose().tolist():
      sols.extend([[x+y for x,y in zip(l,v,strict=True)],[x-y for x,y in zip(l,v,strict=True)]])
   for t in range(cap):
      z=[rng.choice([-2,-1,0,1,2])for i in range(Z.ncols())]
      w=(Z*fmpq_mat([[a]for a in z])).entries();sols.append([x+y for x,y in zip(l,w,strict=True)])
   for w in sols:
      Y=[];j0=0
      for u,P0,Q,k in groups:
         G=fmpq_mat(k,k,w[j0:j0+k*k]);j0+=k*k;E=diag(G)
         if E is None:break
         A1,ev=E;A2=P0*A1;B2=A1.inv()*Q
         for i,x in enumerate(ev):
            Y.append([[A2[j,i]for j in range(a)],[v+x*w for v,w in zip(u,D,strict=True)],B2.tolist()[i]])
      else:
         return Y,meta
   meta['spectral_probes']=len(sols);return None,meta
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
         Y,meta=repair(L0,C,goal);meta.update(parameter=t,tag=tag);R.append(meta);print(meta,time.perf_counter()-tt,flush=True)
         if Y:
            Y,_=merge(Y);n0=len(Y);file=f'2x6x8_m{n0}_Q_F362-residue-B-group-repair-{tag}.txt.gz';h0=put_exact(q,Y,file);meta.update(archive=file,raw_sha=h0,products=n0);print('FOUND',meta,flush=True)
      (p/'F362-ORLY74-R73-POLE-RESIDUE-B-GROUP-REPAIR.json').write_text(json.dumps(dict(records=R,source=name,seconds=time.perf_counter()-tt,
       scope='Remove the one-dimensional incompatible B residue, factor blocks with proportional truncated B, test if the missing physical B slice lies in the sum of grouped A/C channel rectangles. Rank-preserving extension if each small coefficient block admits exact diagonalization.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
