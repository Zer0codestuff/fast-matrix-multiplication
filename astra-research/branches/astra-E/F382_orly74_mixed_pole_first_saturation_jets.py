"""First-order saturation jets and one-dyad rank-one rescue at exact mixed poles."""
from itertools import product,combinations
from collections import Counter
from flint import fmpq,fmpq_poly,fmpq_mat
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def join(A,B):return fmpq_mat([x+y for x,y in zip(A.tolist(),B.tolist(),strict=True)])
def sparse(V):return [[j,str(w)]for j,w in enumerate(V)if w]
def matdyad(A,C):
    return fmpq_mat([[x[i]*y[j]for x,y in zip(A,C,strict=True)]for i,j in product(range(len(A[0])),range(len(C[0])))])
def run(arc,ends):
 t0=time.perf_counter();J=json.loads((p/arc).read_text());K=json.loads((p/ends).read_text());q,T=get(J['source']);n=len(T);a,b,c=[len(U)for U in T[0]]
 raw=[[U[j]for U in T]for j in range(3)];A,B,C=raw;goal=matdyad(A,C)*fmpq_mat(B)
 W=[];out=[];dest=p/(arc.replace('F368-','F382-',1).replace('.json','-JET.json'))
 for r in J['arcs']:
   if not r.get('exact'):continue
   R=next(S for S in K['records']if S['direction']==r['direction'])
   V=[]
   for U in r['numerators']:
       z=fmpq_poly()
       for i,w in U:z[i]=fmpq(w)
       V.append(z)
   VA=[primitive(V[g*a:(g+1)*a])for g in range(n)]
   VC=[primitive(V[n*(a+b)+g*c:n*(a+b)+(g+1)*c])for g in range(n)]
   for t,p0,p1,p2 in R['all_rational_candidates']:
       if t=='None' or p1[0] is not None or p1[1]!=73:continue
       s=fmpq(t);U=[[w(s)for w in L]for L in VA];V=[[w(s)for w in L]for L in VC];P=matdyad(U,V);K0=null(P);assert K0.ncols()==1
       Ic=ys(P);H=cols(P,Ic);PG=join(H,goal);assert PG.rank()>=74
       U1=[[w.derivative()(s)for w in L]for L in VA];V1=[[w.derivative()(s)for w in L]for L in VC]
       Z=(matdyad(U1,V)+matdyad(U,V1))*K0
       if join(H,Z).rank()==73:
          print('need higher jet',t,flush=True);continue
       S=join(H,Z);I=ys(S.transpose());SI=rows(S,I).inv();D=SI*rows(goal,I);assert S*D==goal
       Zmat=fmpq_mat(a,c,Z.entries());zrank=Zmat.rank()
       R0=rows(Zmat,ys(Zmat.transpose()));L0=cols(Zmat,ys(Zmat))
       piL=null(L0.transpose()).transpose();piR=null(R0)
       # linear subspace of the augmented span with columns or rows inside
       # the geometric jet supports.
       Q0=[];Q1=[];Q2=[]
       for w in S.transpose().tolist():
          M=fmpq_mat(a,c,w);U0=piL*M;V0=M*piR;Q0.append(U0.entries());Q1.append(V0.entries());Q2.append(U0.entries()+V0.entries())
       NX=[null(fmpq_mat(W).transpose())for W in (Q0,Q1,Q2)]
       rec=dict(parameter=t,jet_rank=zrank,pole_pair_kernel=sparse(K0.entries()),jet_support=sparse(Z.entries()),
         bounded_fibre_dims=[Y.ncols()for Y in NX],bounded_fibre_has_new_axis=[any(Y[73,j]for j in range(Y.ncols()))for Y in NX],rank73_items=len(Ic),added_rays=0,archives=[])
       print('jet',rec,time.perf_counter()-t0,flush=True)
       out.append(rec);dest.write_text(json.dumps(dict(source=arc,records=out,seconds=time.perf_counter()-t0),separators=(',',':'))+'\n')
       # In the smallest jet support rectangle search every one-parameter
       # primitive corner of the affine slice of the augmented space.
       A1=NX[2];pivot=next((j for j in range(A1.ncols())if A1[73,j]),None)
       if pivot is None:continue
       b0=cols(A1,[pivot])/A1[73,pivot];G=A1*null(rows(A1,[73]))
       b=S*b0;KK=S*G;solution=[]
       def add(x):
          M=fmpq_mat(a,c,x.entries());Y=ys(M)
          if len(Y)!=1:return
          U=cols(M,Y);I1=ys(U.transpose());V=rows(U,I1).inv()*rows(M,I1)
          assert U*V==M
          E=SI*rows(x,I);assert S*E==x and E[73,0]
          solution.append((U.entries(),V.entries(),E))
       add(b)
       for w in KK.transpose().tolist():
          X=[fmpq_poly([x,y])for x,y in zip(b.entries(),w,strict=True)];P0=fmpq_poly()
          for (i,j),(u,v)in product(combinations(range(a),2),combinations(range(c),2)):
             z=X[i*c+u]*X[j*c+v]-X[i*c+v]*X[j*c+u]
             if z:P0=P0.gcd(z)if P0 else z
             if P0 and P0.degree()==0:break
          for z,e in P0.roots()if P0 else [(fmpq(1),1)]:add(fmpq_mat(a*c,1,[g(z)for g in X]))
       rec['added_rays']=len(solution)
       for u,v,e in solution:
          G0=join(H,S*e);L=ys(G0.transpose());B0=rows(G0,L).inv()*rows(goal,L);assert G0*B0==goal
          X=[[U[g],Y,V[g]]for g,Y in zip(Ic,B0.tolist(),strict=False)]+[[u,B0.tolist()[-1],v]]
          X,_=merge(X)
          if len(X)<74:
              f=f'2x6x8_m{len(X)}_Q_F382-mixed-jet-{len(out)}-{len(rec["archives"])}.txt.gz'
              sha=put_exact(q,X,f);rec['archives'].append([f,sha]);print('FOUND',f,sha,flush=True)
       dest.write_text(json.dumps(dict(source=arc,records=out,seconds=time.perf_counter()-t0),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
