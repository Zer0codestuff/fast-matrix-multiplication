import itertools as I
from fractions import Fraction as Q
import json

seen=heavy=0
for T in range(1,11):
  for lowbits in range(1<<max(0,T-1)):
    low=[True]+[bool(lowbits&(1<<i)) for i in range(T-1)]+[True]
    for outbits in range(1<<T):
      emit=[int(bool(outbits&(1<<i))) for i in range(T)]
      for M in (1,2):
        a=0
        while sum(emit[a:])>=2*M:
          assert low[a]
          j=a
          got=0
          while got<2*M:
            got+=emit[j]
            j+=1
          e=j
          while not low[e]:e+=1
          d=sum(emit[a:e])
          assert d>=2*M
          if d>4*M:
            u=j
            while not low[u]:u-=1
            eh=sum(emit[u:e])
            assert low[u] and low[e] and all(not x for x in low[u+1:e])
            assert eh>=d-2*M and 2*eh>=d and eh>2*M
            heavy+=1
          a=e
          seen+=1
        assert sum(emit[a:])<2*M
mono=0
for n in range(2,201):
  for i in range(2*n):
    a=Q(i,n);b=Q(i+1,n)
    f=lambda x:1-x/2+x*x/16
    assert f(a)>f(b)>=Q(1,4)
    mono+=1
print(json.dumps({"complete_segments":seen,"heavy_excursions":heavy,"monotone_profiles":mono},sort_keys=True))

