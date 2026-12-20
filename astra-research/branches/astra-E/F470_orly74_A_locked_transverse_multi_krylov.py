"""Exact joint carrier search including a primitive F467 transverse A direction."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F205_multivariate_B_pencil_Krylov import closure
from itertools import product,combinations
import gzip,json,sys,time

def read(seed):
 J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'))
 D=json.load(open(f'F467-ORLY74-A-LOCKED-TRANSVERSE-seed{seed}.json'));L=[K for K in D['extras']if K.get('exact')];assert len(L)==1
 q,T=get(J['source']);a,b,c=map(len,T[0]);conv=lambda Y:[[list(map(Q,v))for v in V]for V in Y]
 A0,C0=conv(J['A_directions']),conv(J['C_directions']);C=[U[2]for U in T];n=len(T);S=[]
 for K in L[0]['numerators']:
  v=P()
  for i,u in K:v[i]=Q(u)
  S.append(v)
 A=[S[g*a:(g+1)*a]for g in range(n)];B=M([[S[n*a+g*b+i][0]for i in range(b)]for g in range(n)])
 x=[list(map(lambda q:q[0],Z))for Z in A];D0=[];g,h=J['packet'];assert x[g]==x[h]
 for U in A:
  V=primitive(U);a0=next(i for i,v in enumerate(U)if v[0]);s=U[a0][0]/V[a0][0]
  assert max(v.degree()for v in V)<=1 and all(v[0]==s*w[0]for v,w in zip(U,V,strict=True))
  D0.append([s*w[1]for w in V])
 assert D0[g]==D0[h]
 assert M(x)==M([U[0]for U in T])+sum((Q(t)*M(U)for t,U in zip(D['center_controls'],A0,strict=True)),M(n,a))
 return J,D,q,x,B,C,D0,A0,C0

def run(seed):
 tt=time.perf_counter();J,D,q,A,B,C,U,A0,C0=read(seed);a,b,c=map(len,[A[0],B.tolist()[0],C[0]]);n=len(A)
 P0=matdyad(A,C);I=ys(P0.transpose());PI=rows(P0,I).inv();D=sorted(set(range(a*c))-set(I));PD=rows(P0,D)
 def op(X):
  L=PI*rows(X,I);return L,rows(X,D)-PD*L
 Z=[U]+A0;EA=[op(matdyad(W,C))for W in Z];EC=[op(matdyad(A,W))for W in C0];EAC=[[op(matdyad(W,V))for V in C0]for W in Z]
 assert closure(B,[EA[0][0]],[EA[0][1]]) is not None
 masks={};best=[]
 def test(i,j):
  X=tuple(sorted(i));Y=tuple(sorted(j));p0=(X,Y)
  if p0 in masks:return masks[p0]
  L=[EA[g]for g in X]+[EC[h]for h in Y]+[EAC[g][h]for g,h in product(X,Y)]
  V=closure(B,[X[0]for X in L],[X[1]for X in L]);r=V.ncols()if V is not None else None
  masks[p0]=r
  if r and (not best or len(X)+len(Y)>max(len(x)+len(y)for x,y,k in best)):
   best.append((X,Y,r));print('improved',best[-1],time.perf_counter()-tt,flush=True)
  return r
 live=[((0,),())]
 for depth in range(1,len(Z)+len(C0)):
  G=set()
  for x,y in live:
   for j in range(1,len(Z)):
    if j not in x:
     u=tuple(sorted((*x,j)))
     if test(u,y):G.add((u,y))
   for j in range(len(C0)):
    if j not in y:
     v=tuple(sorted((*y,j)))
     if test(x,v):G.add((x,v))
  print('depth',depth,len(G),len(masks),time.perf_counter()-tt,flush=True)
  if not G:break
  live=sorted(G)
 obj=dict(seed=seed,source=J['source'],center=F'F467-ORLY74-A-LOCKED-TRANSVERSE-seed{seed}.json',best=best,largest_live=live,cells=[dict(A=a,C=c,invariant_rank=r)for (a,c),r in sorted(masks.items())],primitive_transverse_A=[[str(w)for w in V]for V in U],scope='Joint exact noncommutative-Krylov sufficient criterion for affine primitive transverse A together with subsets of previous A/C directions. Negative cells do not exclude exact unordered cancellation or nonlinear multivariate chart.')
 open(f'F470-ORLY74-PRIMITIVE-TRANSVERSE-JOINT-CARRIERS-seed{seed}.json','w').write(json.dumps(obj,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
