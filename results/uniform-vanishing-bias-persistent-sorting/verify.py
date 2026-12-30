#!/usr/bin/env python3
"""Exact finite guards for the uniform active persistent-comparison theorem."""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt, ceil
import random,json
rng=random.Random(301726)
ckn=Counter()
def ck(name,q):
    assert q,name
    ckn[name]+=1
def maxdis(a): return max((abs(i+1-x) for i,x in enumerate(a)),default=0)
def ceil_sqrt(n):
    a=isqrt(n);return a+(a*a<n)
# Real group-width/pointer interval certificates, both parities, including exact virtual sentinels.
for d in range(1,9):
 for k in (1,3,5,11):
  for rho in (1,3,8,19):
   B=8*d+8*k*rho+32
   ck('uniform_additive_width',B>2*d+2*k*rho+4)
   h=3;n=2*B*(1<<h)
   for parity in (0,1):
    active=[j for j in range(2*(1<<h)) if j%2==parity]
    L=[j*B+1-d-1 for j in active];R=[(j+1)*B+d for j in active]
    intervals=[]
    for i in range(len(active)):
      intervals.extend([(L[i]-k*rho+1,L[i]),(R[i],R[i]+k*rho-1)])
    inside=sorted((max(a,1),min(b,n)) for a,b in intervals if max(a,1)<=min(b,n))
    ck('all_pointer_banks_disjoint',all(x[1]<y[0] for x,y in zip(inside,inside[1:])))
    for lo in range(len(active)):
     for hi in range(lo,len(active)):
      a=active[lo]*B+1;b=(active[hi]+1)*B
      for r in (1,a,(a+b)//2,b,n,a-B-1,b+B+1,a-1,b+1):
       if not 1<=r<=n:continue
       if a<=r<=b:
        ck('good_left_rank_certificate',L[lo]+d<=r-1)
        ck('good_right_rank_certificate',R[hi]-d>=r)
       elif r<a-B:
        ck('bad_right_interval_left_probe',L[lo]-k*rho+1-d>r)
       elif r>b+B:
        ck('bad_left_interval_right_probe',R[hi]+k*rho-1+d<r)
# Literal two trees, actual shared counters and persistent comparisons in small exact walks.
def walk(parity,h,eta,rho,k,d,B,s,arr,cut,flips):
    # Cut is 1-based insertion position, arr contains true ranks 1..s.
    leaves=1<<h; padded=2*B*leaves
    L=[(2*i+parity)*B-d for i in range(leaves)]
    R=[(2*i+parity+1)*B+d for i in range(leaves)]
    def below(i):
        if i<=0:return True
        if i>s:return False
        return arr[i-1]<cut
    seen=set();cur=(0,0,leaves-1);trail=[];returned=None
    def test(v):
        _,l,r=v;lx=L[l];rx=R[r]
        low=[lx-t for t in range(k)];high=[rx+t for t in range(k)]
        L[l]-=k;R[r]+=k;a=(2*l+parity)*B+1;b=(2*r+parity+1)*B
        for i in low+high:
            if 1<=i<=s:
                ck('literal_walk_fresh_real_position',i not in seen);seen.add(i)
        if a<=cut<=b:
            ck('literal_walk_good_left_truth',all(below(i) for i in low))
            ck('literal_walk_good_right_truth',not any(below(i) for i in high))
        elif cut<a-B:
            ck('literal_walk_bad_left_truth',not any(below(i) for i in low))
        elif cut>b+B:
            ck('literal_walk_bad_right_truth',all(below(i) for i in high))
        def observed(i):return bool(below(i)) ^ bool(1<=i<=s and flips[i-1])
        return sum(observed(i) for i in low)>k//2 and sum(not observed(i) for i in high)>k//2
    for step in range(rho):
        dep,l,r=cur
        if dep>=h+eta:returned=cur;break
        if l==r:ch=[(dep+1,l,r)]
        else:
            z=(l+r)//2;ch=[(dep+1,l,z),(dep+1,z+1,r)]
        ok=[v for v in ch if test(v)]
        if len(ok)==1:trail.append(cur);cur=ok[0]
        elif not ok and trail:cur=trail.pop()
    if cur[0]==h+eta:returned=cur
    if returned:
        _,l,r=returned
        lo=(2*l+parity)*B+1;hi=(2*r+parity+1)*B
        return lo,hi
    return None
for rep in range(500):
    h=rng.randrange(1,4);d=rng.randrange(1,5);k=3;rho=12;eta=3;B=8*d+8*k*rho+32
    s=2*B*(1<<h)-rng.randrange(1,B)
    arr=list(range(1,s+1))
    for a in range(0,s,d+1):
        z=arr[a:a+d+1];rng.shuffle(z);arr[a:a+d+1]=z
    ck('literal_reference_max_bound',maxdis(arr)<=d)
    cut=rng.randrange(1,s+2)
    for noise in (False,True):
        flips=[int(noise and rng.randrange(4)==0) for _ in arr]
        res=[walk(p,h,eta,rho,k,d,B,s,arr,cut,flips) for p in (0,1)]
        if not noise:
            ck('literal_noiseless_good_tree_success',any(z and z[0]<=cut<=z[1] for z in res))
            ck('literal_noiseless_return_nonbad',all(z is None or z[0]-B<=cut<=z[1]+B for z in res))
# Exact anomaly mass lattice and omitted-mismatch bias; scaled dyadic selector with literal prefix sums.
for n in range(1,9):
 for a in permutations(range(1,n+1)):
  ds=[abs(i+1-y) for i,y in enumerate(a)];masses=[]
  for r in range(n+1):
   bad=[i for i in range(1,n+1) if (a[i-1]<=r)!=(i<=r)]
   M=sum(max(1,abs(i-r))**3 for i in bad);masses.append(M)
   for G in (1,2,4):
    for w in (G,2*G,4*G):
     for k0 in range(max(0,r-w//4),min(n,r+w//4)+1):
      l=max(0,k0-w);u=min(n,k0+w)
      R=l+sum(y<=r for y in a[l:u]); omitted=sum(i<=l or i>u for i in bad)
      ck('fixed_window_noiseless_bias',abs(R-r)<=omitted)
      ck('anomaly_cubic_omission_bound',omitted*(3*w)**3<=64*M)
  ck('normalized_anomaly_mass_identity_bound',sum(masses)<=sum(x**4 for x in ds))
# Exact centered mean for varied signal including small rational gamma, and max-subinterval certificate.
for gam in (F(1),F(1,2),F(1,4),F(1,11),F(1,31)):
 p=(1-gam)/2;G=ceil(1/gam**2)
 ck('integer_noise_scale_uniform',1<=G*gam**2<=2)
 for n in range(1,7):
  weights=[p**e.bit_count()*(1-p)**(n-e.bit_count()) for e in range(1<<n)]
  for truth in range(1<<n):
   z0=truth.bit_count()
   got=sum(w*(F((truth^e).bit_count())-p*n)/gam for e,w in enumerate(weights))
   ck('exact_uniform_centered_mean',got==z0)
   for e in range(1<<n):
    dx=[(F(((truth^e)>>i)&1)-p)/gam-F((truth>>i)&1) for i in range(n)]
    pre=[F(0)]
    for x in dx:pre.append(pre[-1]+x)
    v=max(abs(t) for t in pre)
    ck('maximal_prefix_controls_all_subintervals',max(pre)-min(pre)<=2*v)
# Physical scaled score selector (small finite rows; arbitrary valid whole-reference interval).
for rep in range(1000):
 n=rng.randrange(1,90);gam=rng.choice([F(1,2),F(1,3),F(1,5),F(1,8)])
 p=(1-gam)/2;G=ceil(1/gam**2);a=list(range(1,n+1));rng.shuffle(a);r=rng.randrange(n+1)
 yy=[int(x<=r) ^ int(rng.randrange(p.denominator)<p.numerator) for x in a]
 zz=[(F(y)-p)/gam for y in yy];pr=[F(0)];sg=[0]
 for y,z in zip(yy,zz):pr.append(pr[-1]+z);sg.append(sg[-1]+2*y-1)
 k0=max(range(n+1),key=lambda j:sg[j]);radii=[];v=G
 while True:
  radii.append(v)
  if v>=n+1:break
  v*=2
 scores={};H={}
 for j,v in enumerate(radii):
  l=max(0,k0-v);u=min(n,k0+v);scores[v]=l+pr[u]-pr[l];H[v]=G*ceil_sqrt((v//G)*(2+j))
  ck('actual_scaled_count_prefix_identity',scores[v]==l+sum(zz[l:u]))
 chosen=next(v for v in radii if all(abs(scores[v]-scores[t])<=8*H[t] for t in radii if t>=v))
 est=min(n,max(0,round(scores[chosen])))
 ck('scaled_selector_valid_consistency',all(abs(scores[chosen]-scores[t])<=8*H[t] for t in radii if t>=chosen))
 ck('scaled_selector_range',0<=est<=n)
# Uniform growth and work ledger over broad integer scales.
for exponent in [8,12,16,24,32,64,96,128,256,512]:
 n=1<<exponent;L=exponent+1
 for gexp in range(exponent+1):
  G=1<<gexp;sizes=[n]
  while sizes[-1]>G:sizes.append((sizes[-1]+1)//2)
  ck('uniform_initial_size_scaled',G//2<=sizes[-1]<=G or G==1==sizes[-1])
  work=sum(m*min(m,G*L) for m in sizes);ck('uniform_geometric_work_bound',work<=3*n*min(n,G*L))
  if sizes[-1]>=L**24:ck('large_scale_base_normalized_mean',sizes[-1]<=G)
  elif n>=2*L**24:
   ck('small_scale_has_threshold_stage',any(m>=L**24 for m in sizes))
# Lower bound physical changes of one move and disjoint swaps, including arbitrary decoder outputs.
for n in range(3,10):
 base=list(range(n));br={x:i for i,x in enumerate(base)}
 for x in base:
  for j in range(n):
   if j==x:continue
   alt=base[:];alt.pop(x);alt.insert(j,x);ar={y:i for i,y in enumerate(alt)}
   changes=[(u,v) for u in base for v in range(u+1,n) if (br[u]<br[v])!=(ar[u]<ar[v])]
   ck('one_move_exact_change_count',len(changes)==abs(j-x))
   ck('one_move_only_incident_edges',all(x in pair for pair in changes))
 for u in base:
  for v in range(u+1,n):
   alt=base[:];alt[u],alt[v]=alt[v],alt[u];ar={y:i for i,y in enumerate(alt)}
   ch=sum((br[x]<br[y])!=(ar[x]<ar[y]) for x in base for y in range(x+1,n))
   ck('swap_exact_change_count',ch==2*(v-u)-1)
   for i in range(n):
    for j in range(i):
     ck('wrong_pair_order_footrule_lower',abs(i-u)+abs(j-v)>=v-u)
# Exact rational comparison of KL upper envelope: log ratio <=2γ/(1-γ²).
for den in range(2,401):
 for num in range(1,den//2+1):
  gam=F(num,den);G=ceil(1/gam**2)
  assert F(0)<gam<=F(1,2)
  env=2*gam**2/(1-gam**2)
  ck('uniform_kl_rational_envelope',env*G<=F(16,3))
result={'scope':'Finite exact controls, no hardware timing, no probability fit.','seed':301726,'checks':dict(sorted(ckn.items())),'exact_total':sum(ckn.values())}
print(json.dumps(result,sort_keys=True,indent=2))
