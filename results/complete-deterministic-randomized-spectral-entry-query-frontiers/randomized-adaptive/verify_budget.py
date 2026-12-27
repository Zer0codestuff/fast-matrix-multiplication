from fractions import Fraction as F
import json
c=0
for p in (1,2):
 for e in (F(1,8),F(1,16),F(1,32),F(1,64),F(1,128)):
  for l in range(12):
   t=F(1,2**l)
   if t<=e:continue
   for a in (F(1,4),F(1,2),F(3,4),F(999,1000)):
    # monotone possible known lower budget k/H with every prefix bounded by final.
    k=a*t/e
    if k<1:continue
    for b in (F(0),F(1,4),F(1,2),F(1)):
     ks=[1+(k-1)*((F(j+1,l+1))**2*b) for j in range(l+1)]
     assert all(1<=x<=k for x in ks)
     ts=[F(1,2**j) for j in range(l+1)]
     assert sum((x/z)**p for x,z in zip(ks,ts))<=2/e**p
     assert sum(1/z for z in ts)<=2/e
     c+=1
print(json.dumps(dict(path_ledgers=c),sort_keys=True))
