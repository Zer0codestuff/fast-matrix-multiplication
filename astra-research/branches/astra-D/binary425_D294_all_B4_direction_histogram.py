from collections import Counter
from itertools import combinations
def span(X):
 s={0}
 for x in X:s|={x^y for y in s}
 return s
P=(1,2,4,8); V=span(P)
cnt=Counter();te=Counter();rep={}
for Q in combinations(range(1,32),4):
 U=span(Q)
 if len(U)!=16 or U==V:continue
 F=Counter(x^y for x in P for y in Q if x^y)
 S={0};R=[];W=0
 for x,w in sorted(F.items(),key=lambda z:(-z[1],z[0])):
  if x in S:continue
  S|={x^y for y in S};W+=w;R.append(x)
  if len(R)==4:break
 cnt[W]+=1
 if len(R)==4 and S not in (U,V):te[W]+=1;rep.setdefault(W,(P,Q,R))
print('all two independent four-ray palettes except coincident support',sum(cnt.values()))
print('four independent sums weighted upper distribution',sorted(cnt.items()))
print('best greedy witnesses at pairwise distinct supports',sorted(te.items()))
print('peak representative',rep[max(rep)])
