"""Finite integer replay of F565's symbolic chart boundaries; not a geometry proof."""
from itertools import product
from pathlib import Path
import json

def cartan_min(d,rho,total):
 extra=total-rho
 if extra<0 or extra>d-1:return -10**12
 return (d-1)*rho+extra*(d-2)-extra*(extra-1)//2

R=[]
for n in range(9,161):
 d=n-1
 m=max(5*n,((1<<(n-1))+n)//(n-1)+1)
 r=2*m+n-2;p=m+n;k=p
 cutoff=(n+2)*m+n-2
 # At Yang equality the only possible profile is minimal l=rho=d.
 start=[(rho,l) for rho in range(d,d+3) for l in range(rho,d+6)
        if d*rho+(d-4)*l<=2*d*(d-2)]
 assert start==[(d,d)] and 2*n*m-6>cutoff
 initial=[(rho,l) for rho in range(d,d+3) for l in range(rho,d+6)
          if d*rho+(d-4)*l<=2*d*(d-1) and cartan_min(d,rho,l)<=l+d*(d-1) and l>d]
 assert initial==[(d,d+1),(d+1,d+1)]
 summary={}
 for rho0,l0 in initial:
  for q in range(1,d+6):
   cc=[]
   for rv in range(max(1,rho0-q),d+2):
    hi=(2*d*(d-1)-2*(d-1)*q-d*rv)//(d-4)
    for lv in range(max(rv,d+1-q),hi+1):
     if cartan_min(d,rv,lv)>lv+d*(d-1)-(d-1)*q:continue
     cc.append((rv,lv))
   if q==1:assert cc==([(d-1,d),(d,d)] if rho0==d else [(d,d)])
   elif q==2:assert cc==([(d-2,d-1),(d-1,d-1)] if rho0==d else [(d-1,d-1)])
   elif q==3:assert cc==([(d-3,d-2)] if rho0==d else [])
   else:assert not cc
   if cc:summary[f'rho{rho0}_q{q}']=cc
 assert d*(r-m-2)+d-1==d*m+(d-1)**2-2
 assert (n+1)*m-2 == ((m-n)+(r-m+d*m-(d-1)*m))-(-(d-1)*m)
 assert cutoff-((n+1)*m-2)==p
 assert n*m-p>1<<(n-1)
 assert (n-1)*(m//1)-n>1<<(n-1)
 assert (5*n+11)*m>5*cutoff # scalar many-blocks n+2.2 bound
 assert 3*n*m>2*cutoff
 assert 2*(n-1)*m-6>cutoff
 gaps={
 'F438':(n-1)*(m-3)-(m+n)-(m+2),
 'F449_regular':(n-1)*(m-2)-(m-1),
 'F449_outside':(n-1)*(m-1)-4-(m+1),
 'binary_large_corrected':(n-3)*(m-2)-(m+n-5),
 'ternary':2*(m-2)-(m+n-4),
 'parity_times_three':(m+2)*(n-3)-3*(2*n-5),
 'virtual':(n-4)*(m-2)-(m+1),
 }
 assert min(gaps.values())>0
 if n in [9,10,11,12,16,24,64,160]:R.append(dict(n=n,m=m,R=cutoff,p=p,summary=summary,gaps=gaps))
Path('F567-general-n2m-exact-parameter-census.json').write_text(json.dumps(R,indent=2)+'\n')
print('PASS n=9..160 chart arithmetic and every endpoint inequality at the minimum displayed m; slopes nonnegative in m, exclusive/conic strict, no geometric premise tested')
