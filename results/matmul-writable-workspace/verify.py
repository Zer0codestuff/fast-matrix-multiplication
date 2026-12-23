import itertools
from fractions import Fraction as Q
import json

buckets=0
for r,c in ((1,8),(2,6),(3,4),(4,4)):
    for mask in range(1,1<<(r*c)):
        d=mask.bit_count()
        groups={}
        for i in range(r):
            deg=((mask>>(i*c))&((1<<c)-1)).bit_count()
            if deg:
                j=deg.bit_length()-1
                groups[j]=groups.get(j,0)+1
        e=max(n*(1<<j) for j,n in groups.items())
        assert e<=d and 2*c.bit_length()*e>=d
        buckets+=1

epochs=0
for N in range(2,170):
    d=N*N
    for s in range(1,d//4+1):
        ep=d//(2*s)
        assert 4*s*ep>=d
        assert (2*s-s)*ep>=d//4
        epochs+=1

mixed=0
def mult(a,b):
    out=[Q(0)]*4
    for i,j in itertools.product(range(4),repeat=2):
        if i&j==0:
            out[i|j]+=a[i]*b[j]
    return tuple(out)
def inv(a):
    w,x,y,z=a
    return (1/w,-x/w**2,-y/w**2,-z/w**2+2*x*y/w**3)
for c0,d0,cx,cy,dx,dy in itertools.product(range(1,4),range(1,4),range(-2,3),range(-2,3),range(-2,3),range(-2,3)):
    f=(Q(c0),Q(cx),Q(cy),Q(7))
    g=(Q(d0),Q(dx),Q(dy),Q(-4))
    m=mult(f,inv(g))[3]
    prop=f[3]/g[0]-f[0]*g[3]/g[0]**2
    fresh=-(f[1]*g[2]+f[2]*g[1])/g[0]**2+2*f[0]*g[1]*g[2]/g[0]**3
    assert m==prop+fresh
    mixed+=1

shape=0
for q in range(1,66):
  for b in range(1,2*q+1):
    for mu2 in range(0,4*q+1):
      p=Q(mu2,4)
      if p<=b:
        e=b-p+p*p/(4*b)
        assert e>0
      else:
        e=max(0,2*b-p)**2/Q(4*b)
        assert (e==0)==(p>=2*b)
      if b<=q/2:
        assert (e==0)==(mu2>=8*b)
      shape+=1
print(json.dumps({"dyadic_masks":buckets,"workspace_epochs":epochs,"rational_mixed_divisions":mixed,"exact_shape_thresholds":shape},sort_keys=True))

