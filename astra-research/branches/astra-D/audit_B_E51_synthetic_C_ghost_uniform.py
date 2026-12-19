"""Independent exact affine-ghost delta and cohort audit for B's exterior C coordinate."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache as memo
from itertools import product
from random import Random
import sys,time,json
D=Path(__file__).resolve().parent
B=D.parent/'astra-B';sys.path.insert(0,str(B))
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,trace,N
from compile_E51_arithmetic import reverse_gap_formula,multishear
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from E37_odd_deleted_row_fill import tkey

def run(d,K,h):
 n=2*d+1;t=d-2;a=2*d-len(K)
 P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False);_,proj,_,_=multishear(n,K)
 tags=tuple((k,w,h)for f,T in trace(M,d)for k,w,h in T);I={tkey(t):i for i,t in enumerate(tags)}
 def build(p,**kw):return build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
 A0,V0=build(0);A1,V1=build(0,row_ghost=True);X=reverse_gap_formula(A0,V0,I,K,d,True);ev=transfer(A0,A1,X);A=tuple(ev(v).x for v in V1)
 B0,B=build(1);C0,V=build(2);C1,C,CP=build(2,synthetic_column_ghost=True,metadata_K=tuple(range(d+1)),metadata_diagonal=True)
 Ra,Rb,Rc=map(rows,(A0,B0,C0))
 assert C1.n-C0.n==n
 var=C1.n
 @memo(None)
 def deriv(z):
    if z<0:return -deriv(-z)
    if z==var:return F(1)
    if z<=C1.n:return F(0)
    k,u,v=C1.code[z]
    return deriv(u)+deriv(v)if k=='A' else deriv(u)*v
 # Verify the full bilinear contraction with one selected ghost is the zero tensor,
 # independently of the original full-trilinear source check.
 T=defaultdict(F);affected=0
 for i,z in enumerate(C):
    k=deriv(z)
    if not k:continue
    U=Ra(A[i]);V0b=Rb(B[i])
    if not U or not V0b:continue
    affected+=1
    w=-t if tags[i][0]in ('tri','cube')and d in tags[i][1]else 1
    for (p0,x),(q0,y)in product(U.items(),V0b.items()):T[p0,q0]+=w*k*x*y
 assert not any(T.values()),(d,K,[(k,z)for k,z in T.items()if z][:10])
 Y=[C0.zero]*n
 Y[-1]=-C0.atom((2*d)*a+h)-C0.atom((2*d)*a+d-1)
 cv=transfer(C0,C1,Y);C2=tuple(cv(v).x for v in C)
 rng=Random(625400+n);prime=65521
 def fp(T):
    Z=[0,*[rng.randrange(prime)for _ in range(T.n)]]
    q=lambda j:Z[j] if j>=0 else -Z[-j]
    for k,i,j in T.code[T.n+1:]:
       Z.append((q(i)+q(j)if k=='A'else q(i)*j.numerator*pow(j.denominator,-1,prime))%prime)
    return Z
 ZA,ZB,ZC=[fp(T)for T in (A0,B0,C0)]
 reopened=set();removed=set();original=new=0
 for i,tag in enumerate(tags):
   if not (ZA[abs(A[i])]or Ra(A[i])) or not (ZB[abs(B[i])]or Rb(B[i])):continue
   b=bool(ZC[abs(V[i])]or Rc(V[i]));c=bool(ZC[abs(C2[i])]or Rc(C2[i]));original+=b;new+=c
   if b and not c:removed.add(tag)
   if c and not b:reopened.add(tag)
 assert reopened=={('column',(d,j),1)for j in range(d)},(d,K,reopened)
 assert removed==({('column',(h,j),1)for j in range(d+1) if j!=h}|{('column',(h,d),4)}),(d,K,removed)
 k0=0
 for i,j in product(range(d+1),K):
    for x,y in ((0,1),(2,3)):
     assert not Rc((cv(CP[x,i,j])+cv(CP[y,i,j])).x),(d,i,j,x)
     k0+=1
 # C-only moving direction never changes either off-diagonal sum used by aggregate.
 for i in K:
    T0=defaultdict(F)
    for j in range(d+1):
       z=Rc((cv(CP[2,i,j])+cv(CP[3,i,j])).x)
       for k,x in z.items():T0[k]+=(-t if j==d else 1)*x
    assert not any(T0.values())
 return dict(d=d,S=K,chosen=h,ghost_contraction_tensor_coefficients_checked=len(T),ghost_supported_nonzero_rank1_pairs=affected,original_active_before_common_reductions=original,new_active=new,diff=new-original,reopened=len(reopened),removed=len(removed),protected_selected_pairs=k0)
if __name__=='__main__':
 O=[]
 for d,K,h in [(5,(3,),3),(7,(3,5),5),(9,(3,4,6),4),(16,(3,4,5),3)]:
    t=time.perf_counter();R=run(d,K,h);O.append(R);print(R,time.perf_counter()-t,flush=True)
    Path('audit_B_E51_synthetic_C_ghost_uniform_result.json').write_text(json.dumps(O,indent=2)+'\n')
