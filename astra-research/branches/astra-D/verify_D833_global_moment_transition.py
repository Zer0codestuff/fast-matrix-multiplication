#!/usr/bin/env python3
"""Exact lower global p-pressure on rank-one Kronecker inputs; bounded coefficient max."""
from verify_D832_eighth_moment_branching import A,B,G,pair_dot,product,Counter,Fraction,Path,json,sms,load

def main():
 T=load(); U=[[int(x)for x in t[0]]for t in T]; V=[[int(4*x)for x in t[1]]for t in T]; W=[[int(4*x)for x in row]for row in sms(Path('d801-dps-public-4x4x4-accurate_P.sms'))]
 umax=max(max(w*w for w in c)*sum(x*x for x in a)*sum(y*y for y in b)for a,b,c in T); assert umax==8
 CC=[Counter(map(abs,w))for w in zip(*W)]
 aa=[(i,j,A[4*i+j])for i,j in product(range(4),repeat=2)if A[4*i+j]];bb=[(i,j,B[4*i+j])for i,j in product(range(4),repeat=2)if B[4*i+j]]
 z=Counter()
 for S in G:
  U0=[Counter()for q in range(48)]; V0=[Counter()for q in range(48)]
  pair_dot.table=U
  for R in G:
   for T0,d in zip(U0,pair_dot(aa,R,S)):T0[abs(d)]+=1
  pair_dot.table=V
  for R in G:
   for T0,d in zip(V0,pair_dot(bb,S,R)):T0[abs(d)]+=1
  for a,b,w in zip(U0,V0,CC):
   for u,n in a.items():
    for v,m in b.items():
     for zz,g in w.items():z[zz*u*v]+=n*m*g
 assert max(z)==128 and sum(z.values())==16*48*len(G)**3
 norm2=8;normalizer=len(G)**3
 mom={str(k):str(Fraction(sum(j**k*v for j,v in z.items()),normalizer*16**k*norm2**(k//2)))for k in (2,4,6,8,10,12)}
 n=160; e=477; unit=2**20
 def floor_monomial(j):
  if j==0:return 0
  L=unit**n*j**(2*e);R=(16**2*norm2)**e
  lo,hi=0,unit
  while hi**n*R<=L:hi*=2
  while lo+1<hi:
   m=(hi+lo)//2
   if m**n*R<=L:lo=m
   else:hi=m
  assert lo**n*R<=L<hi**n*R
  return lo
 above=Fraction(sum(c*floor_monomial(j)for j,c in z.items()),normalizer*unit)
 assert above>1
 assert (Fraction(43,64)**16*2**9)<1 # raises κ_(35/8) upper to the 16th power.
 out=dict(a=A,b=B,max_multiplier_squared=str(umax),all_output_histogram_of_scaled_absolute_child_multiplier=dict(sorted(z.items())),powers=mom,
          top_intensity=str(Fraction(z[max(z)],normalizer)),max_scaled_multiplier=max(z),
          exact_mean_square_input_and_output_units=16,pressure_root_lower_bound="35/8",pressure_root_upper_bound="477/80",witness_lower_at_477_over_80=str(above))
 print(json.dumps(out),flush=True);Path('verify-D833-global-moment-transition.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
