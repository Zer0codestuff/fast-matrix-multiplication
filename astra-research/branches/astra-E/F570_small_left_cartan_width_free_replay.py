"""Finite arithmetic verification of the F568 n=7,8 exceptional profiles and endpoint gaps."""
from pathlib import Path
import json

def cartan(d,rho,total):
 extra=total-rho
 if extra<0 or extra>(d-1)*rho:return 10**8
 q,k=divmod(extra,d-1)
 return (d-1)*rho+sum((d-2-i)*(q+(i<k)) for i in range(d-1))
def cartan_fixed_e2(d,rho,total,e2):
 extra=total-rho-e2
 if extra<0 or extra>(d-2)*e2 or e2>rho:return 10**8
 q,k=divmod(extra,d-2)
 return (d-1)*rho+(d-2)*e2+sum((d-3-i)*(q+(i<k)) for i in range(d-2))
O={}
for n in [7,8]:
 d=n-1;m=n
 R=(n+2)*m+n-2
 origs=[(rho,l) for rho in range(d,d+3) for l in range(max(d+1,rho),d+8)
    if d*rho+(d-4)*l<=2*d*(d-1) and cartan(d,rho,l)<=l+d*(d-1)]
 assert origs== ([(6,7),(6,8),(6,9),(6,10),(6,11),(7,7)] if n==7 else [(7,8),(7,9),(8,8)])
 e2={str(l):[v for v in range(1,d+1) if cartan_fixed_e2(d,d,l,v)<=l+d*(d-1)] for rho,l in origs if rho==d and l>d+1}
 assert e2==({'8':[1,2],'9':[1],'10':[1],'11':[1]} if n==7 else {'9':[1]})
 qs={}
 for rho in [d,d+1]:
  for q in range(1,d+6):
   cc=[]
   for rv in range(max(1,rho-q),d+2):
    bound=(2*d*(d-1)-2*(d-1)*q-d*rv)//(d-4)
    for lv in range(max(rv,d+1-q),bound+1):
     if cartan(d,rv,lv)<=lv+d*(d-1)-(d-1)*q:cc.append((rv,lv))
   if q==1:
    want=[(d-1,d),(d,d)] if rho==d else [(d,d)]
    if n==7 and rho==d:want=[(d-1,d),(d-1,d+1),(d-1,d+4),(d,d)]
    assert cc==want,(n,rho,q,cc)
   elif q==2:assert cc==([(d-2,d-1),(d-1,d-1)] if rho==d else [(d-1,d-1)])
   elif q==3:assert cc==([(d-3,d-2)] if rho==d else [])
   else:assert not cc
   if cc:qs[f'rho{rho}_q{q}']=cc
 assert 3*n*m>2*R and (n+3)*m>R
 assert (n-1)*(m-3)-(m+n)>m+2
 assert (n-3)*(m-2)>m+n-5 and (n-4)*(m-2)>m+1
 assert (n-1)*(m-2)>m+n-4
 assert n*(n-1)//2>2*n+1
 assert 2*(n-1)*m-6>R
 assert (n-1)*m-n>n
 O[n]=dict(n=n,minimal_m=m,rank_to_exclude=R,physical=origs,e2=e2,crossed=qs)
Path('F570-small-left-cartans-width-free-replay.json').write_text(json.dumps(O,indent=2)+'\n')
print('PASS n=7/8 exact original and crossed exceptional lists, absolute minimum-width gaps; F569 geometry not a numerical implication.')
