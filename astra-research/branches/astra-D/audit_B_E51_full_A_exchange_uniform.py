"""Independent raw-ghost simultaneous E51 A exchange and obstruction guard after C lift."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache as memo
from itertools import product
from random import Random
from math import comb
import sys,time,json
D=Path(__file__).resolve().parent
B0=D.parent/'astra-B';sys.path.insert(0,str(B0))
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,trace,N
from compile_E51_arithmetic import multishear
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from E37_odd_deleted_row_fill import tkey
from audit_B_E51_pi_gamma_displacement import canon_cube,basevars

def upd(X,Y,w=F(1)):
 for i,v in Y.items():
    u=X.get(i,0)+w*v
    if u:X[i]=u
    else:X.pop(i,None)
 return X

def solve(A,rows0,nn,g):
 H={}
 for U in rows0:
   V={i-nn:v for i,v in U.items()if i>=nn};Z={i:-v for i,v in U.items()if i<nn}
   while V:
     k=min(V);x=V[k]
     if k not in H:
       H[k]=({i:v/x for i,v in V.items()},{i:v/x for i,v in Z.items()});break
     P,Q=H[k];upd(V,P,-x);upd(Z,Q,-x)
   else:raise AssertionError(('not independent',len(H),len(Z)))
 assert len(H)==g
 F0={}
 for i,(V,R)in sorted(H.items(),reverse=True):
   Q=dict(R)
   for j,w in V.items():
     if j!=i:upd(Q,F0[j],-w)
   F0[i]=Q
 for U in rows0:
   Q={i:v for i,v in U.items()if i<nn}
   for i,w in U.items():
     if i>=nn:upd(Q,F0[i-nn],w)
   assert not Q
 return [F0[j]for j in range(g)]

def run(d,K,h,final=False):
 n=2*d+1;t=d-2;a=2*d-len(K)
 P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False);_,proj,_,_=multishear(n,K)
 tags=tuple((k,w,h)for f,T in trace(M,d)for k,w,h in T);I={tkey(t):i for i,t in enumerate(tags)}
 def build(p,**kw):return build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
 A0,V0=build(0);A1,V1=build(0,row_ghost=True);B,BV=build(1);C0,CV=build(2);C1,C1V=build(2,synthetic_column_ghost=True)
 nn=A0.n;g=A1.n-nn;assert g==len(K)*n
 P0,sec=basevars(d,K);P0=[('edge',(2,0),4)]+P0
 S0={('edge',(h,j),0):('edge',(h,j),4)for j in range(d)if j not in K and j!=1}
 for b in K:
   if b==h:continue
   S0[canon_cube((2,b,0))]=('edge',(b,0),4)
   S0[('edge',(b,d-1),0)]=('edge',(b,d-1),3)
 if final:S0[('edge',(h,1),0)]=('edge',(1,h),8)
 assert set(S0)<=set(P0) and len(set(S0.values()))==len(S0)
 P1=[S0.get(p,p)for p in P0]
 EA=rows(A1);AB=rows(B);AC=rows(C0)
 S2=[[EA(V1[I[tkey(k)]])for k in G]for G in (P0,P1)]
 Y0,Y1=[solve(A0,f,nn,g)for f in S2]
 diff=[upd(dict(y),x,F(-1))for x,y in zip(Y0,Y1,strict=True)]
 # Independently verify the explicit affine versions, not B's old-pivot change-of-basis solver.
 def evalA(F0):
    F1=[sum((v*A0.atom(i)for i,v in z.items()),A0.zero)for z in F0]
    ev=transfer(A0,A1,F1)
    return tuple(ev(f).x for f in V1)
 AV0=evalA(Y0);AV1=evalA(Y1)
 Y=[C0.zero]*n;Y[-1]=-C0.atom((2*d)*a+h)-C0.atom((2*d)*a+d-1)
 cv=transfer(C0,C1,Y);CV1=tuple(cv(v).x for v in C1V);var=C1.n
 @memo(None)
 def deriv(z):
    if z<0:return -deriv(-z)
    if z==var:return F(1)
    if z<=C1.n:return F(0)
    k,u,v=C1.code[z]
    return deriv(u)+deriv(v)if k=='A' else deriv(u)*v
 # Verify the cross-effect of the A and C substitutions vanishes independently.
 C1D=[defaultdict(F)for r in range(g)]
 for i,tag in enumerate(tags):
   e=deriv(C1V[i])
   if not e:continue
   w=-t if tag[0]in ('tri','cube')and d in tag[1]else 1
   for j,z in EA(V1[i]).items():
    if j<nn or not diff[j-nn]:continue
    for p0,q0 in AB(BV[i]).items():C1D[j-nn][p0]+=q0*w*e*z
 V=defaultdict(F)
 for U,Y in zip(diff,C1D,strict=True):
   for (i,u),(p,z)in product(U.items(),[(p,z)for p,z in Y.items()if z]):V[i,p]+=u*z
 assert not any(V.values())
 rng=Random(625410+n);prime=65521
 def fp(T):
    Z=[0,*[rng.randrange(prime)for _ in range(T.n)]]
    q=lambda j:Z[j] if j>=0 else -Z[-j]
    for k,i,j in T.code[T.n+1:]:Z.append((q(i)+q(j)if k=='A'else q(i)*j.numerator*pow(j.denominator,-1,prime))%prime)
    return Z
 ZA,ZB,ZC=[fp(T)for T in (A0,B,C0)];AA=rows(A0)
 def nz(x,F0,read):return bool(F0[abs(x)]or read(x))
 old=set();new=set()
 for i,tag in enumerate(tags):
   if not nz(BV[i],ZB,AB) or not nz(CV1[i],ZC,AC):continue
   if nz(AV0[i],ZA,AA):old.add(tag)
   if nz(AV1[i],ZA,AA):new.add(tag)
 removed=old-new;reopen=new-old
 protected_groups=[('column',(b,j),5)for b in K for j in range(d+1)if j not in K];assert set(protected_groups)<=new
 R0=dict(d=d,S=K,chosen=h,new_pivot_rows=len(P1),exchanges=len(S0),preserved_ghost_solution_dimensions=g,cross_tensor_touched_coefficients=len(V),original_raw_rank=len(old),new_raw_rank=len(new),savings=len(old)-len(new),predicted=d+len(K)-3+int(final),changed_coordinate_forms=sum(bool(y)for y in diff),removed=sorted(removed),restored=sorted(reopen),new_rank_after_same_cubic_and_columns=len(new)-2*comb(len(K),3)-len(K))
 assert R0['savings']==R0['predicted'],R0
 return R0
if __name__=='__main__':
 O=[];final=len(sys.argv)>1 and sys.argv[1]=="final"
 for d,K,h in [(5,(3,),3),(7,(3,5),5),(9,(3,4,6),4),(16,(3,4,5),3)]:
    t=time.perf_counter();R=run(d,K,h,final);O.append(R);print({k:v for k,v in R.items()if k not in ('removed','restored')},time.perf_counter()-t,flush=True)
    Path('audit_B_E51_final_A_exchange_uniform_result.json' if final else 'audit_B_E51_full_A_exchange_uniform_result.json').write_text(json.dumps(O,indent=2)+'\n')
