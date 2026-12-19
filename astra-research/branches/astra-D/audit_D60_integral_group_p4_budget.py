"""Complete nested GL4(Z) paired prefixes, and exact group-separable p4 budget, D59 integral gauges fixed."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import permutations,product
import json,subprocess,time
from sympy import Matrix,eye
from audit_D59_integral_joint_ragged import D,Q,O,Outer,groups,S,flags,exact,shape
from audit_D58_integral_ragged_group_prices import base,closure,loop
from audit_E_F03_common_factor import profile
N=48;t=time.time()
F0,stats=flags(O,1,(1,2,3),unit_primes=());print('complete GL4(Z) profiles',len(F0),stats,flush=True)

def group_release(T):return tuple(min(T[i],T[j])for i,j in groups)

def coord():
 H={}
 for p in permutations(range(4)):
  m={b:a for a,b in enumerate(p)}
  L=[max(min(m[i]for i,k in U[1]),min(m[k]for i,k in U[0]))for U in Outer]
  H.setdefault(group_release(L),p)
 return H
F1=coord();print('distinct grouped coordinate profiles',len(F1),flush=True)
F2={}
for R,G in F0:
 T=group_release([sum(bool(m&(1<<i))for m in R)for i in range(len(O))]);F2.setdefault(T,G)
# The raw grouped release antichain uses larger release as weakly cheaper. Keep ties once.
F2={r:p for r,p in F2.items()if not any(q!=r and all(y>=x for x,y in zip(r,q))for q in F2)}
print('grouped rational-to-Z maximal profiles',len(F2),flush=True)

def outer(z,G1):
 G0=Matrix(z['A_gauge']);C=eye(7);i,j,v,m=z['C_shear_wide_mask'];v=F(v)
 if v:C[i,j]=int(v);assert v.denominator==1
 G=[G0,Matrix(G1),C];I=[x.inv()for x in G];T=[]
 assert all(abs(g.det())==1 for g in G)
 for X in O:
  Z=[I[j]*X[j]*G[(j+1)%3]for j in range(3)];assert all(k.q==1 for A in Z for k in A)
  T.append(tuple({(a,b):F(str(S[a,b]))for a in range(S.rows)for b in range(S.cols)if S[a,b]}for S in Z))
 return T

def run():
 J=json.loads((D/'audit_D59_integral_joint_ragged_result.json').read_text())['cases'];A0=base.copy();A0,_,_=loop(A0,False);A0,_,_=loop(A0,True)
 for z in J:q=tuple(z['shape']);A0[q]=min(A0[q],z['rank'])
 A0=closure(A0);A=A0
 H={};rounds=[];Fphys=[]
 for z in J:
  T=outer(z,eye(4));P=z['partitions'];X=profile(T,P);L=[(max(X[i][0],X[j][0]),X[i][2]+X[j][2])for i,j in groups];Fphys.append((z,L))
 for h in range(10):
  B=A.copy();R={};jobs=[];cfg=[]
  for z,L in Fphys:
   a,b,c=z['orientation']
   for n in range(max(4,b-3),min(N,b+3)+1):
    p=tuple(sorted((a,n,c)));C=[[A[shape((a,w,b))] for w in range(1,n+1)]for a,b in L]
    if sum(U[0]for U in C)>=A[p]:continue
    line=' '.join(map(str,(n,4,len(L),len(F2),*(k for V in C for k in V),*(m for T in F2 for m in T))));jobs.append((p,z,n,L,C));cfg.append(line)
  s=subprocess.check_output([str(D/'audit_D43_exact_axis_budget_dp.run')],input='\n'.join(cfg)+'\n',text=True)
  selected={}
  for (p,z,n,L,C),line in zip(jobs,s.splitlines(),strict=True):
   rr,k,*w=map(int,line.split())
   if rr<B[p]:B[p]=rr;selected[p]=(rr,k,w,z,n,L,C)
  print('selected',len(selected),'jobs',len(jobs),flush=True)
  for p,(rr,k,w,z,n,L,C) in selected.items():
   G=list(F2.values())[k];T=outer(z,G);q=(z['orientation'][0],n,z['orientation'][2]);P=[z['partitions'][0],w,z['partitions'][2]];X=profile(T,P)
   K=Counter((max(X[i][0],X[j][0]),max(X[i][1],X[j][1]),X[i][2]+X[j][2])for i,j in groups)
   assert rr==sum(A[shape(r)]*n for r,n in K.items())
   inp=' '.join(map(str,(n,4,len(L),len(F1),*(k for V in C for k in V),*(m for T in F1 for m in T))))+'\n'
   coord0=int(subprocess.check_output([str(D/'audit_D43_exact_axis_budget_dp.run')],input=inp,text=True).split()[0]);assert rr<=coord0
   R[p]=dict(shape=p,orientation=q,base=A[p],rank=rr,coordinate_p4=coord0,partitions=P,A_gauge=z['A_gauge'],B_gauge=G,C_shear_wide_mask=z['C_shear_wide_mask'],outer_coefficients=exact(T),source=S['file'],leaf_histogram=[(r,n,A[shape(r)])for r,n in sorted(K.items())])
  rounds.append(dict(round=h+1,jobs=len(jobs),direct=len(R)));print(rounds[-1],time.time()-t,flush=True)
  if not R:break
  H.update(R);A=closure(B)
 else:raise RuntimeError('not stabilized')
 U=dict(scope='cap48 integral D59 ordinary/paired/ragged prior, D59 raw A/C gauge and widths held fixed, vary B extent at most±3 and every positive B-axis width under complete nested GL4(Z) maximal profiles; exact grouped width DP and same ordinary closure to fixed point',source=S['file'],rounds=rounds,direct=len(H),postclosing=sum(A[q]<A0[q]for q in A),strict_B_gauge=sum(z['rank']<z['coordinate_p4']for z in H.values()),profiles=(len(F0),len(F1),len(F2)),cases=sorted(H.values(),key=lambda z:-(A0[tuple(z['shape'])]-z['rank'])),elapsed=time.time()-t)
 (D/'audit_D60_integral_group_p4_budget_result.json').write_text(json.dumps(U,indent=2)+'\n');print({k:v if k!='cases'else v[:6]for k,v in U.items()},flush=True)
if __name__=='__main__':run()
