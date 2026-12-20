from itertools import product
from math import ceil
m, n = 10, 6
R = 84
r = R - n*m
v = {}
for increments in product(range(7),repeat=5):
    rho,*_ = increments
    if rho<5 or tuple(sorted(increments,reverse=True))!=increments: continue
    l = sum(increments)
    skew = sum(j*x for j,x in zip(range(4,-1,-1),increments))
    if m+l<=r and skew<=l+5*(r-2*m) and 5*rho+l<=10*(r-2*m):
        v.setdefault(rho,set()).add(l)
assert v == {5:set(range(5,14)),6:{6,7,10}}
assert tuple(15+out+tail for out,tail in [(6,11),(7,12),(8,12)])==(32,34,35)
assert ceil((24*10+2)/5)==49 and 6*10+1==61 and 7*10+2==72
assert min(180+max(20-k,0)+max(-k,k-22) for k in range(61))==178
h=m+2
assert 4+5*(r-h)==5*m+16-(h-m)==64
prices = [(5*(2*9-11)-(R-(54+14)), r-14+2),
          (5*(2*m-12),r-16+1),
          (5*(m-1)-4,r-(m+4)+1),
          (3*(2*m-12),r-(m+3)),
          (2*(2*m-12),r-(m+2)),
          (2*m-11,r-16),
          (2*(m-2),r-13)]
assert prices==[(19,12),(40,9),(41,11),(24,11),(16,12),(9,8),(16,11)]
assert all(x>y for x,y in prices)
p=m+6
pd=r-m
source=m-5*m
image=6+5*m-p
target=(m-6)+pd+5*m-image
det=target-source
assert (p,source,image,target,det,R-det,6*m-(R-det))==(16,-40,40,28,68,16,44)
assert p-(m-1)-6+1==2 and 44>2**5
print("physical Cartan", {k:sorted(x) for k,x in v.items()})
print("shift lower/upper", prices)
print("polar degree", det, "; exclusive", R-det)
