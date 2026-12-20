"""Repair dyad-deficient rank-74 poles by replacing a minimal number of endpoint factors."""
from collections import Counter
from itertools import product,combinations,permutations
from flint import fmpq,fmpq_poly,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def stack(A,B):return fmpq_mat([a+b for a,b in zip(A.tolist(),B.tolist(),strict=True)])
def candidates(goal,A0,C0,Astock,tag,cap):
  a,c=len(A0[0]),len(C0[0]);n=len(A0)
  V=fmpq_mat([[A0[g][i]*C0[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);J=ys(V);r=len(J);VX=cols(V,J)
  G=stack(VX,goal);K=ys(G);delta=len(K)-r
  if delta==0:return [],dict(rank=r,delta=0)
  if delta>3 or r>=74:return [],dict(rank=r,delta=delta)
  C=cols(G,K);I=ys(C.transpose());CC=rows(C,I).inv()*rows(goal,I);RI=[i for i in range(r,len(K))]
  T=rows(CC,RI);P=cols(T,ys(T)).inv();mask=[]
  JJ=ys(T)
  for j in range(r):
     z=rows(CC,[j]);v=cols(z,JJ)*P
     if v*T==z:mask.append(j)
  meta=dict(rank=r,delta=delta,eligible=len(mask),tag=tag,candidates=0,solvable=0)
  if len(mask)<delta:return [],meta
  # The final basis may use multiple different rank-one rays coming from the
  # same fixed-factor slot; only the total number of dyads matters.
  W=[]
  for U in combinations(mask,delta):
     O=[i for i in range(r)if i not in U];P0=cols(VX,O)
     D=stack(P0,goal);Q=ys(D);D0=cols(D,Q);assert len(Q)<=r
     I=ys(D0.transpose());DI=rows(D0,I).inv();H=len(O);extra=len(Q)-H
     pool=[];Qn=fmpq_mat(0,extra);seen=set()
     A1=[*A0,*Astock]
     matrices=[]
     def offer(a0,c0):
       nonlocal Qn
       v=fmpq_mat([[x*y]for x,y in product(a0,c0)]);z=DI*rows(v,I)
       if D0*z!=v:return
       e=tuple(z.entries()[H:]);s=canonical(e)[0]
       if s is None or s in seen:return
       W0=fmpq_mat(Qn.tolist()+[list(e)])
       if W0.rank()==Qn.nrows():return
       Qn=W0;pool.append((list(a0),list(c0)));seen.add(s)
     for g in range(n):
        offer(A0[g],C0[g]);offer(Astock[g],C0[g])
     Dpi=rows(D0,[i for i in range(a*c)if i not in set(I)])
     I0=[i for i in range(a*c)if i not in set(I)]
     if len(pool)<extra:
       for leg,T0 in [(0,C0),(1,A1)]:
        cache=set()
        for X in T0:
           can,f=canonical(X)
           if can is None or can in cache:continue
           cache.add(can)
           M=fmpq_mat(a*c,a if leg==0 else c)
           for i,j in product(range(a),range(c)):
               if leg==0:M[i*c+j,i]=X[j]
               else:M[i*c+j,j]=X[i]
           V0=DI*rows(M,I);Z=rows(M,I0)-Dpi*V0;E=null(Z)
           for v in E.transpose().tolist():
               if leg==0:offer(v,X)
               else:offer(X,v)
           if len(pool)>=extra:break
        if len(pool)>=extra:break
     meta['candidates']+=1
     if len(pool)<extra:
        if meta['candidates']>=cap:break
        continue
     meta['solvable']+=1
     AC=[(A0[J[j]],C0[J[j]])for j in O]+pool[:extra]
     N=fmpq_mat([[U[i]*W[j]for U,W in AC]for i,j in product(range(a),range(c))])
     I0=ys(N.transpose());BB=rows(N,I0).inv()*rows(goal,I0);assert N*BB==goal and len(AC)==N.ncols()
     W=[[u,v,w]for (u,w),v in zip(AC,BB.tolist(),strict=True)]
     return W,meta
  return [],meta

def run(name,endpoint,cap):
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
         if p0 is not None or r>=74:continue
         L0=[[u(fmpq(t))for u in V]if t!='None' else [u[max(U.degree()for U in V)]for u in V]for V in W]
         Y,meta=candidates(goal,L0,C,A,tag,cap);meta['parameter']=t;R.append(meta);print(meta,time.perf_counter()-tt,flush=True)
         if Y:
            n0=len(Y);file=f'2x6x8_m{n0}_Q_F357-repaired-stock-pole-{tag}.txt.gz';h0=put_exact(q,Y,file);meta.update(archive=file,raw_sha=h0,products=n0);print('FOUND',meta,flush=True)
      (p/'F357-ORLY74-NONLINEAR-POLE-MINIMAL-REPAIR.json').write_text(json.dumps(dict(records=R,source=name,seconds=time.perf_counter()-tt,
       scope='At tested incompatible poles, remove δ basis slots only if the projection of the target defect does not grow, then search exact rank-one replacements using native fixed-C/A fibres. No statement about arbitrary replacements, alternative pole families, or rank lower global.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
