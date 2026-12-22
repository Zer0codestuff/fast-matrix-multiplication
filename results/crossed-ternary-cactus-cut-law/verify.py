from itertools import permutations, product
from collections import Counter
import json
q=3; M=q*q
ps=list(permutations(range(q)))
xs,zs=zip(*product(range(q),repeat=2))
words=list(product(range(q),repeat=4))
cnt=Counter()
seen=set()
def cmap(v,w):
 p=list(range(M))
 def r(j):
  while p[j]!=j:j=p[j]
  return j
 for rows in (v,w):
  D={}
  for i,x in enumerate(rows):
   if x in D:p[r(i)]=r(D[x])
   else:D[x]=i
 return [r(i) for i in range(M)]
def colors(C):
 k=sorted(set(C))
 any0=set()
 for w in product(range(q),repeat=len(k)):
  d=dict(zip(k,w))
  g=tuple(d[i] for i in C)
  if all(g.count(j)==q for j in range(q)):
   any0.add(g)
 return sorted(any0)
def codeword(w):
 x,y,z,h=w
 return (q*x+y,M+q*y+z,2*M+q*z+h,3*M+q*h+x)
def opt(win,extra,D):
 E=sorted({c for w in win for c in codeword(w)})
 idx={c:i for i,c in enumerate(E)}
 EQ=[tuple(idx[c] for c in codeword(w)) for w in win]
 GE=[tuple(idx[c] for c in codeword(w)) for w in extra]
 edges=len(E)
 state=[-1]*edges
 def visit(state):
  fine=state[:]
  while True:
   opts=[set(range(D+1)) if z<0 else {z} for z in fine]
   for L in EQ:
    sm=sum(max(0,fine[c]) for c in L); n=sum(fine[c]<0 for c in L)
    a=D-sm
    if not 0<=a<=n*D:return
    for c in L:
     if fine[c]<0:opts[c]&=set(range(max(0,a-(n-1)*D),min(a,D)+1))
   for L in GE:
    sm=sum(max(0,fine[c]) for c in L); n=sum(fine[c]<0 for c in L)
    a=D+1-sm
    if a>n*D:return
    for c in L:
     if fine[c]<0:opts[c]&=set(range(max(0,a-(n-1)*D),D+1))
   if not all(opts):return
   els=[j for j in range(edges) if len(opts[j])==1 and fine[j]<0]
   if els:
    for j in els:fine[j]=next(iter(opts[j]))
   else:break
  j=min((j for j in range(edges) if fine[j]<0),key=lambda j:(len(opts[j]),-sum(j in L for L in EQ),-sum(j in L for L in GE)),default=-1)
  if j<0:return fine
  for x in sorted(opts[j]):
   fine[j]=x
   ans=visit(fine)
   if ans is not None:return ans
 ans=visit(state)
 if ans is not None:return {c:a for c,a in zip(E,ans)}


TERNS=[
 [(0,0,0),(1,1,1),(3,2,1),(4,0,0),(5,1,1),(7,1,1),(8,2,0)],
 [(0,0,0),(1,1,0),(4,2,0),(5,0,2),(6,2,3),(8,1,0)],
 [(0,0,3),(2,2,0),(4,0,0),(5,1,2),(6,1,0),(7,2,0)],
 [(0,0,0),(1,1,2),(3,1,3),(4,2,3),(5,1,3),(7,0,2),(8,2,0)]
]
T=[{k:(i,c) for k,i,c in bank} for bank in TERNS]
actual=Counter()
orders=Counter()
for word in words:
 forms=codeword(word)
 if any(c%M not in b for c,b in zip(forms,T)):
  continue
 (b,eb),(c,ec),(d,ed),(a,ea)=tuple(row[k%M] for row,k in zip(T,forms))
 exponent=ea+eb+ec+ed
 actual[a,b,c,d,exponent]+=1
 orders[exponent]+=1
expected={(a,b,a,b,3):1 for a,b in product(range(q),repeat=2)}
assert {k:v for k,v in actual.items() if k[-1]<=3}==expected
assert sum(orders.values())==22 and sum(orders.values())-orders[3]==13
counts=Counter()
tested=0
for perm in permutations(range(M)):
 if perm in seen:continue
 ys=[x//q for x in perm]; ws=[x%q for x in perm]
 A=cmap(list(zip(ws,xs)),list(zip(ys,zs))); ca=Counter(A)
 if len(ca)<q or max(ca.values())>q:continue
 B=cmap(list(zip(xs,ys)),list(zip(zs,ws))); cb=Counter(B)
 if len(cb)<q or max(cb.values())>q or len(set(zip(A,B)))<M:continue
 for U,V,Y,W in product(ps,repeat=4):
  seen.add(tuple(q*Y[ys[q*U[x]+V[z]]]+W[ws[q*U[x]+V[z]]] for x,z in zip(xs,zs)))
 cnt['rough']+=1
 counts['rough_mass']=len(seen)
 if not any(len(set(zip(a,b)))==M for a,b in product(colors(A),colors(B))):continue
 cnt['color']+=1
 counts['color_mass']+=len({tuple(q*Y[ys[q*U[x]+V[z]]]+W[ws[q*U[x]+V[z]]] for x,z in zip(xs,zs)) for U,V,Y,W in product(ps,repeat=4)})
 win=list(zip(xs,ys,zs,ws));wi=set(win)
 support=set(c for w in win for c in codeword(w))
 extra=[w for w in words if w not in wi and all(c in support for c in codeword(w))]
 assert extra
 for D in (0,1,2):
  tested+=1
  assert opt(win,extra,D) is None,(perm,D)
assert cnt=={'rough':66,'color':45}
assert tested==135
print(json.dumps({
 "native_entries":sum(map(len,TERNS)), "source_words":len(words),
 "nonzero_degree_histogram":sorted(orders.items()), "literal_prefix_coefficients":4*(q**4),
 "rough_orbits":cnt["rough"],"rough_labelled_permutations":counts["rough_mass"],
 "colorable_orbits":cnt["color"],"colorable_labelled_permutations":counts["color_mass"],
 "low_order_integer_csp_infeasible":tested
},sort_keys=True))
