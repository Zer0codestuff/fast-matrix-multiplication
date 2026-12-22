#!/usr/bin/env python3
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as Q
import contextlib,io,json,math
from F618_general_live_state_projection_screen import R,conv,wt,Wt,BIT,coords
from F619_integral_projection_cover import target,maybe_nn
P=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
 from F573_verify_cyclic_mixed_scc import STRASSEN,CLASSICAL
def trace(terms):return tuple((tuple(a),tuple(b),tuple(c[2*i+j]for j,i in product(range(2),repeat=2)))for a,b,c in terms)
def mul(a,b):return tuple(sum(a[2*i*k if False else 2*i+k]*b[2*k+j]for k in range(2))for i,j in product(range(2),repeat=2))
def adj(m):a,b,c,d=m;return(d,-b,-c,a)
Z=[(0,1),(1,-1),(1,0)]+[(1,2+i)for i in range(6)]
def realize(cfg,scheme):
 J=[(Z[a][0],Z[b][0],Z[a][1],Z[b][1])for a,b in cfg]
 H=list(map(adj,J))
 det=math.prod(m[0]*m[3]-m[1]*m[2]for m in J)
 return tuple(tuple(mul(mul(H[g],f),J[(g+1)%3])for g,f in enumerate(t))for t in scheme),det
def support(t):return tuple(sum((x!=0)<<j for j,x in enumerate(f))for f in t)
pack=[]
for m,cfg in json.loads((P/'F588_ALL_STRASSEN_GL2_SUPPORTS.json').read_text())['patterns']:
 t,D=realize(cfg,trace(STRASSEN));pack.append((tuple(support(r) for r in t),cfg,7))
seen=set()
Q0=[(0,2),(2,0),(1,0),(0,1),(1,2),(2,1),(1,3)]
for cfg in product(Q0,repeat=3):
 t,D=realize(cfg,trace(CLASSICAL));m=tuple(support(r)for r in t)
 e=tuple(sorted(m))
 if e not in seen:seen.add(e);pack.append((m,cfg,8))
def prepare(s,h):
 q=conv(s);x,y,z=(h>>2,h>>1&1,h&1);C=(2*x+y,2*y+z,2*z+x)
 F=[R[g,c,p0]for g,(c,p0)in enumerate(zip(C,q))]
 visible=[a for a in BIT if any(all(F[g][0][a[g]]>>j[g]&1for g in range(3))for j in coords)]
 Value=[]
 for g in range(3):
    K=[0]*16
    for m in range(1,16):
        i=(m&-m).bit_length()-1;K[m]=F[g][0][i]|K[m^(1<<i)]
    Value.append(K)
 def pos(t):
    x,y,z=[Value[g][a]for g,a in enumerate(t)]
    return (x<<8)|(y<<4)|z
 @__import__('functools').lru_cache(None)
 def trims(t):
    A=tuple(a for a in visible if all(t[g]>>a[g]&1 for g in range(3)))
    if not A:return (0,0,0)
    return tuple(sum(1<<j for j in {a[g]for a in A})for g in range(3))
 return pos,trims,visible
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
 return maybe_nn(*x)
def sc(x):return x[0]+x[1]*11**.5
def main():
 G=json.loads((P/'F634_EXACT_FILTERED_TORUS_CERTIFICATES.json').read_text())['residual']
 T=[]
 for s,h,up,lo in G:
   pos,trims,visible=prepare(s,h);best=None;ends=None;p=[];count=0
   for terms,cfg,kind in pack:
      t=tuple(trims(r)for r in terms)
      S=[pos(r)for r in t if any(r)]
      x=(0,0)
      for j in S:x=add(x,Wt[conv(j)])
      if best is None or not nn(sub(x,best)):
         best=x;ends=(cfg,kind);p=(t,S)
      if not nn(sub(x,target(s))):count+=1
   T.append(dict(s=s,c=h,lower=target(s),price=best,cfg=ends,trimmed=p[0],children=p[1],strict_templates=count))
   if count:print(s,h,best,target(s),ends,count,flush=True)
 f=P/'F637_VISIBLE_TERM_TRIMMING_SCOUT.json';f.write_text(json.dumps(T,indent=1)+'\n')
 print('total',len(T),'any positive',sum(bool(r['strict_templates'])for r in T), 'gauged classical support',len(seen))
if __name__=="__main__":main()
