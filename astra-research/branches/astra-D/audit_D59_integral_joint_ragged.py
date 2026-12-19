"""Independent paired GL_Z flag on p2, all positive p2 widths, and ragged p7 integral shear atlas."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from sympy import Matrix,eye
import json,time,sys,subprocess
from audit_D58_integral_ragged_group_prices import D,A,base,P,Q,S,groups,closure,shape,certificates,G
from audit_D57_common_group_missing_axis import A as Outer
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_D38_multilevel_outer_flags import flags

start=time.time();C,n=certificates();N=48
O=[tuple(Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))for j in range(3))for U in Outer]
G0,stats=flags(O,0,(1,),unit_primes=());print('first axis entire GL_Z maximal masks',len(G0),stats,flush=True)
G1=[]
for m,G in G0:
 H=Matrix(G);assert abs(H.det())==1 and all(v.q==1 for v in H);R=H.inv();M=0
 for k,U in enumerate(O):
  if not any((R*U[0])[0,:]) or not any((U[2]*H)[:,0]):M|=1<<k
 assert M==m[0];G1.append((M,G))
F0={}
for R in range(7):
 W={};h=[sum(1<<j for j in c)for c in combinations(range(7),R)]
 for (X,Y),(i,j,q) in C.items():
  if F(q).denominator!=1:continue
  for z in h:
   m=[bool(x&z and y&z)for x,y in zip(X,Y)];t=tuple(m[a]+m[b]for a,b in groups)
   for s,G in G1:
    h0=Counter((0 if (s>>a&1) and (s>>b&1) else 1, u)for (a,b),u in zip(groups,t,strict=True));K=tuple(h0[k,j]for k in range(2)for j in range(3));W.setdefault(K,(G,(i,j,str(q),z)))
 F0[R]=W
 print('r',R,'joint six-bin integer profile count',len(W),flush=True)

def check(a0,b,c,L,R,lo,hi,G,H):
 U,V=G,H;P0=Matrix(U);I0=P0.inv();P2=eye(7)
 if V[0]>=0:P2[V[0],V[1]]=F(V[2])
 G=[P0,eye(4),P2];I=[x.inv()for x in G];T=[]
 W=[[hi,lo],[b]*4,[L+bool(V[3]>>i&1)for i in range(7)]]
 for X in O:
  V=[I[j]*X[j]*G[(j+1)%3]for j in range(3)]
  T.append(tuple({(a,b):F(str(S[a,b]))for a in range(S.rows)for b in range(S.cols)if S[a,b]}for S in V))
 assert sum(W[0])==a0 and sum(W[2])==c
 t=[]
 for o in T:t.append(tuple(min(max(W[j][a]for a,b in o[j]),max(W[j][b]for a,b in o[(j-1)%3]))for j in range(3)))
 leaf=Counter((max(t[i][0],t[j][0]),b,t[i][2]+t[j][2])for i,j in groups)
 assert all(x.denominator==1 for a in T for z in a for x in z.values());return exact(T),leaf,W
 
def run():
 J=json.loads((D/'audit_D58_integral_ragged_group_prices_result.json').read_text());A0=base.copy()
 # D58 symmetric matched closure: apply homogeneous prices to fixed point, then all ragged seeds.
 from audit_D58_integral_ragged_group_prices import loop
 A0,_,_=loop(A0,False);A0,_,_=loop(A0,True);A=A0
 H={};rounds=[]
 for round in range(10):
  B=A.copy();W={};T=[list(F0[i].items())for i in range(7)]
  a0=' '.join(str(A[q])for q in sorted(A));lines=[str(N),a0]+[' '.join(map(str,(len(R),*(z for k,v in R for z in k))))for R in T]
  res=subprocess.check_output([str(D/'audit_D59_joint_profile_sweep.run')],input='\n'.join(lines)+'\n',text=True).splitlines();seen=int(res[0]);print('numeric candidates',len(res)-1,flush=True)
  for line in res[1:]:
   rr,a0,b,c,lo,i=map(int,line.split());q=shape((a0,4*b,c));R=c%7;L=c//7;hi=a0-lo;K,(H0,V)=T[R][i]
   v,C,partitions=check(a0,b,c,L,R,lo,hi,H0,V)
   assert rr==sum(A[shape(k)]*m for k,m in C.items()) and rr<A[q]
   B[q]=rr;W[q]=dict(shape=q,orientation=(a0,4*b,c),base=A[q],rank=rr,partitions=partitions,A_gauge=H0,C_shear_wide_mask=V,outer_coefficients=v,source=S['file'],leaf_histogram=[(k,m,A[shape(k)])for k,m in sorted(C.items())])
  rounds.append(dict(round=round+1,scored_jobs=seen,direct=len(W)));print(rounds[-1],time.time()-start,flush=True)
  if not W:break
  H.update(W);A=closure(B)
 else:raise RuntimeError('not at fixed point')
 U=dict(scope='cap48 D58 matched homogeneous/ragged integer prior; arbitrary GL2(Z) and all widths on first A axis, fixed uniform second A axis; all balanced ragged width masks and one exact cancellation-producing integral shear on missing axis; ordinary closure and same repricing fixed point',source=S['file'],rounds=rounds,direct=len(H),postclosing=sum(A[q]<A0[q]for q in A),cases=sorted(H.values(),key=lambda z:-(A0[tuple(z['shape'])]-z['rank'])),elapsed=time.time()-start)
 (D/'audit_D59_integral_joint_ragged_result.json').write_text(json.dumps(U,indent=2)+'\n');print({k:v if k!='cases'else v[:6]for k,v in U.items()},flush=True)
if __name__=='__main__':run()
