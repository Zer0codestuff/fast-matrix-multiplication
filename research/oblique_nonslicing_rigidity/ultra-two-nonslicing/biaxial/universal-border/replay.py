"""Independent exact Laurent replay of the field-uniform Vandermonde wrappers."""
from pathlib import Path
from itertools import product
import hashlib,json
P=Path(__file__).parent

def plan(m,n,p,a,c,widths):
 assert m%a==p%c==0;D=(m//a)*(p//c);A=[];H=[[]for _ in range(n)];tot=0
 for j,b in enumerate(widths,1):
  assert 1<=b<=n;u=min(b,D*n-tot)
  if not u:break
  J=[(tot+x)%n for x in range(u)];assert len(set(J))==u
  for x in J:H[x].append(j)
  A.append(J);tot+=u
 assert tot==D*n and all(len(k)==D and len(set(k))==D for k in H)
 return dict(target=[m,n,p],leaf_outside=[a,c],outer_group_count=D,phase_exponents='t^i, call i starts at 1',supports_by_call=A,supports_by_context=H,support_slots=tot)

def coeff(k,pole,ds,q):
 # Sigma lambda = product of inverse geometric polynomials, independently expanded here.
 if k<0:return []
 A=[1]+[0]*k
 for d in ds:
  for i in range(d,k+1):
   z=A[i]+A[i-d];A[i]=z%q if q else z
 return A

def audit(case,q,tail=3):
 M=case['outer_group_count'];n=len(case['supports_by_context']);cols=0;slots_checked=0;min_e=0
 for C in case['supports_by_context']:
  info=[]
  for u in C:
   L=[min(u,v)for v in C if v!=u];d=[abs(u-v)for v in C if v!=u];s=sum(L);eps=(-1)**sum(u>v for v in C if v!=u);assert all(x>0 for x in d)
   info.append((u,s,eps,coeff(s+tail,s,d,q)))
  for r in range(2*M-1):
   A={}
   for e,s,sg,g in info:
    low=r*e-s
    for k in range(min(len(g),tail-low+1)):
     z=A.get(low+k,0)+sg*g[k];A[low+k]=z%q if q else z
   low=min([0,*A]);min_e=min(min_e,low)
   for k in range(low,1):assert A.get(k,0)==int(r==M-1 and k==0),(q,C,r,k,A.get(k));cols+=1
   # Independently use the root-polynomial recurrence for the first higher low degree moments.
   if r<M-1:assert all(not x for x in A.values())
   if r==M-1:assert all(k==0 or not x for k,x in A.items())
   if r==M:assert all(A.get(j,0)==(sum(e==j for e in C)%q if q else sum(e==j for e in C))for j in range(1,tail+1))
  slots_checked+=len(C)
 return dict(target=case['target'],groups=M,calls=len(case['supports_by_call']),field_characteristic=q,negative_and_constant_coefficients=cols,slots=slots_checked,smallest_possible_exponent=min_e)

if __name__=='__main__':
 V=[plan(4,9,1,1,1,[2]*18),plan(6,5,4,2,2,[4,3,5,2,1,5,5,5]),plan(5,7,3,1,1,[6]*17+[4]),plan(4,5,4,2,2,[5,3,4,2,5,5,5])]
 Q=[audit(z,p)for z in V for p in (0,2,3,5,7,11,13,17,19)];
 B=[plan(12,256,1,1,1,[3]*1024),plan(48,2849,1,1,1,[6]*22792)]
 big=[]
 for W in B:
  v=json.dumps(W,sort_keys=True,separators=(',',':')).encode();big.append(dict(target=W['target'],groups=W['outer_group_count'],calls=len(W['supports_by_call']),incidences=W['support_slots'],compressed_rule='cyclic consecutive slots; node t^i',expanded_plan_sha256=hashlib.sha256(v).hexdigest()))
 print(json.dumps(dict(small_exact_replays=Q,laws_verified=len(Q),negative_and_constant_coefficients=sum(x['negative_and_constant_coefficients']for x in Q),larger_profiles=big),indent=2))
