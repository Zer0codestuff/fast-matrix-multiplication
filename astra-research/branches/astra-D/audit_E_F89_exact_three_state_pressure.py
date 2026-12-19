"""Independent raw projective pair graph, exact matching and polynomial audit for F89."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
from functools import lru_cache as memo
from fractions import Fraction as F
from decimal import Decimal,localcontext
from math import gcd,prod
import gzip,hashlib,time,json
D=Path(__file__).parent;E=D.parent/'astra-E'
P=E/'32x32x32_m14180_Q_F88-even-stock.txt.gz'
C=json.loads((E/'F89-32-THREE-STATE-BOUND-EXACT-CERTIFICATE.json').read_text())
F0=json.loads((E/'F88-LITA-32-EXACT-COMMON-FACTOR-RESTRICTIONS.json').read_text())
def parse(l):
 a=list(map(int,l.split()));i=2;V=[]
 assert a[1]>0 and a[0]
 for j in range(3):
  n=a[i];b=[(p,v) for p,v in zip(a[i+1:i+1+2*n:2],a[i+2:i+1+2*n:2],strict=True)];assert n>0 and len(b)==n and all(v for p,v in b) and all(0<=b[k][0]<b[k+1][0]<1024 for k in range(n-1)) and (0<=b[-1][0]<1024);i+=1+2*n
  g=gcd(*(v for p,v in b));g=g if b[0][1]>0 else -g;V.append(tuple((p,v//g) for p,v in b))
 assert i==len(a);return V
def run():
 t=time.time();s=hashlib.sha256();S=[defaultdict(list)for _ in range(3)]
 with gzip.open(P,'rb')as f:
    l=f.readline();s.update(l);assert l==b'FMMQ1 32 32 32 14180\n';n=0
    for i,l in enumerate(f):
      s.update(l)
      for j,Z in enumerate(parse(l)):S[j][Z].append(i)
      n+=1
 assert n==C['rank']==F0['actual_base'] and s.hexdigest()==C['source_sha']==F0['rawsha']
 T={(k,tuple(v))for k,X in enumerate(S)for v in X.values()if len(v)>1};assert T=={(v['mode'],tuple(v['ids']))for v in F0['all_nonsingleton_projective_classes']}
 adj={};edges={}
 for k,p in T:
    assert len(p)==2;a,b=p
    adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a);edges.setdefault(p,set()).add(k)
 seen=set();G=[]
 for a in sorted(adj):
    if a in seen:continue
    V={a};Z=[a];seen.add(a)
    for k in Z:
       for j in adj[k]:
          if j not in V:V.add(j);Z.append(j);seen.add(j)
    assert len(V)==4 and sorted(len(adj[j])for j in V)==[1,1,2,2]
    h=tuple((a,b,c)for a in V for b in adj[a] if a<b for c in edges[a,b]);assert len(h)==3;G.append(h)
 assert len(G)==717
 def max_match(L):
    n=0
    for h in G:
      V=[(a,b)for a,b,c in h if c in L];n+=max((len(h)for k in range(len(V)+1)for h in combinations(V,k)if len(set(p for e in h for p in e))==2*k),default=0)
    return n
 m=[]
 for k,H in enumerate(C['matchings']):
    X=[(mode,tuple(sorted(v)))for mode,v in H];assert set(X)<=T
    assert len(set(i for j,v in X for i in v))==2*len(H)
    M={x[0]for x in X};assert 1<=len(M)<=3-k
    m.append(len(H))
 opt=[max(max_match(L)for L in combinations(range(3),3-k))for k in range(3)];assert m==opt==C['counts'];miss=[n-2*k for k in m];assert miss==C['single_counts']
 x,y=map(F,C['positive_root_certified_bracket']);ex=15;z=prod(m)
 def pol(q):return prod(q**ex-k for k in miss)-z*q**3
 assert all(x**ex>u for u in miss) and pol(x)<0<pol(y);assert 2**15>n
 p0=lambda q: q**ex-miss[2]-m[2]*q
 assert p0(y)<0, 'not yet below the best single-mode positive root'
 with localcontext()as z0:
    z0.prec=50
    def as_dec(x):return Decimal(x.numerator)/Decimal(x.denominator)
    zz=[3*as_dec(w).ln()/Decimal(2).ln()for w in (x,y)]
 nout=dict(source=P.name,raw_sha=s.hexdigest(),rank=n,edge_classes=len(T),raw_component_count=len(G),raw_component_shape='each four vertices in a simple path with exactly three mode-labelled edges',color_histogram=dict(Counter(k for k,v in T)),best_matching_counts=m,singletons=miss,exact_root_bracket=[str(x),str(y)],strict_poly_signs=[-1,1],shape_volume_exponent_interval=list(map(str,zz)),strictly_below_single_mode=True,rounding_error_cap='32/15 in every local side',safe_subtraction_power='4/5',seconds=time.time()-t)
 (D/'audit_E_F89_exact_three_state_pressure_result.json').write_text(json.dumps(nout,indent=2)+'\n');print(nout,flush=True)
if __name__=='__main__':run()
