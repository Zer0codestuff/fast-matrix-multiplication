import json
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import koszul
D=json.load(open('FMM-A608-heterogeneous-six-flag-joint-lower-filter.json'))['seeds']
def strip(x,d,p,n):return sum(((x>>(d*k))&((1<<p)-1))<<(k*p)for k in range(n))
with open('FMM-A611-heterogeneous-six-flag-actual-wedge-input.txt','x')as fp:
 print(len(D),file=fp)
 for i,q in enumerate(D):
  e=q['dim'];T=[(strip(u,6,4,4),strip(v,9,e,3),strip(w,6,4,4))for u,v,w in q['terms']];F=[16,3*e,16]
  V=[u&15 for u,v,w in T];Y=[v for u,v,w in T];W=[w for u,v,w in T];r=koszul(Y,V,W,3*e,4,16,1)
  print(i,0,0,r,0,4,1,*F,len(T),file=fp)
  print(1,2,4,8,file=fp)
  for t in T:print(*t,file=fp)
