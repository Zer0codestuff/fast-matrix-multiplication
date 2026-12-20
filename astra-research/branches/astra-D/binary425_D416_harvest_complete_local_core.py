"""Finite necessary local geometry of D414, arbitrary outer gauges but just its active core."""
from pathlib import Path
import itertools,collections,json,argparse
def basis(L):
 R={}
 for x in L: ins(R,x)
 return R
def ins(R,x):
 while x:
  p=x.bit_length()-1
  if p in R:x^=R[p]
  else:R[p]=x;return True
 return False
def rem(R,x):
 for p in sorted(R,reverse=True):
  if x>>p&1:x^=R[p]
 return x
def xor(xs):
 z=0
 for x in xs:z^=x
 return z
def allspan(B):
 S=[0]
 for x in B:S += [y^x for y in S]
 return S
def bits(x):
 while x:
  y=x&-x;yield y.bit_length()-1;x^=y
def mat(a,b,n=5):return sum(b<<(n*i) for i in bits(a))
def mulact(a,G):return xor(G[i]for i in bits(a))
def gl(n):return [L for L in itertools.permutations(range(1,1<<n),n)if len(basis(L))==n]
def canon(B):
 D=basis(B);R={}
 for p in sorted(D):R[p]=rem(R,D[p]);
 return tuple(R.values())
def orbits(n):
 # Build only the local active core, up to GL2(A)×GL_n(B). Each physical basis is rank-one generated.
 rays=[(a,b,mat(a,b,n))for a in range(1,4)for b in range(1,1<<n)]
 cells={}
 for B in itertools.combinations(rays,n+1):
  if len(basis(a for a,b,x in B))!=2 or len(basis(b for a,b,x in B))!=n:continue
  q=canon(x for a,b,x in B)
  if len(q)==n+1:cells.setdefault(q,B)
 G=[(A,B)for A in gl(2)for B in gl(n)];out=[];cnt=len(cells)
 while cells:
  q=min(cells);T=cells[q]
  orb={canon(mat(mulact(a,A),mulact(b,B),n)for a,b,x in T)for A,B in G}
  for o in orb:cells.pop(o,None)
  out.append({x for x in allspan(q)})
 return rays,out,cnt
def cutmenus(n,T,rays):
 for L0 in itertools.combinations([t for t in rays if t[2]in T],n):
  L=canon(t[2]for t in L0)
  if len(L)==n:yield L

def rank1ab(z):
 a=0;b=0
 for i in range(8):
  q=z>>(10*i)&1023
  if not q:continue
  if b and q!=b:return None
  b=q;a|=1<<i
 return (a,b)if a and b else None
def aenc(a,u):return sum(1<<(2*i)for i in bits(a))|sum(1<<(2*i+1)for i in bits(u))
def benc(v,b):return v|(b<<5)
def arank(a):
 E=[sum(((a>>(2*i+k))&1)<<i for i in range(4))for k in range(2)];return len(basis(E))
def brank(b):return len(basis((b&31,b>>5)))
def testchoice(a,SM,TM,mix,H,LB,TB,need,hist):
 # H=[(small B, large A, large B)] count 2/3. Check XOR corrections and physical disjointness.
 b0,u0,v0=mix
 cs=[];pa=[];pb=[];true=[mat(aenc(a,u0),benc(v0,b0),10)]
 for b,u,v in H:
  pa.append(mat(a,v^v0));pb.append(mat(u,b)^mat(u0,b0));cs.append(mat(a^u,b^v));true.append(mat(aenc(a,u),benc(v,b),10))
 if len(basis([*LB,*pa]))!=len(LB)+need or len(basis([*LB,*pb]))!=len(LB)+need:hist['diagonal']+=1;return False
 if len(basis([*TB,*cs]))!=len(TB)+len(basis(cs)):hist['clean_direct']+=1;return False
 C=[0]
 for z in true:C += [w^z for w in C]
 for z in C[2:]:
  r=rank1ab(z)
  if r and arank(r[0])+brank(r[1])<4:hist['exchange']+=1;return False
 return True

def run(n,maxout=None):
 rays,orbs,cnt=orbits(n)
 hist=collections.Counter();outs=[];cuts=set();cut_counts=[]
 for ti,T in enumerate(orbs):
  tR=canon(T);T5=[mat(a,b)for a,b,x in rays if x in T];t5=canon(T5);l0={}
  for L in cutmenus(n,T,rays):
   if L in l0:continue
   low=set(allspan(L));O=tuple((a,b)for a,b,z in rays if z in T and z not in low)
   l0[L]=O
   if len({a for a,b in O})<2:continue
   cut_counts.append([ti,L,O])
   L5=[mat(a,b)for a,b,x in rays if x in low];l5=canon(L5);assert len(l5)==n
   for a in range(1,5):
    for size in (1,2):
     for B in itertools.combinations(range(1,32),size):
      SS=[mat(a,b)for b in B];TB=canon([*t5,*SS]);
      if len(TB)!=len(t5)+size:continue
      LB=canon([*l5,*([SS[0]^SS[1]]if size==2 else [])]);assert len(LB)==len(l5)+(size==2)
      M=[(b,u,v)for b in B for u,v in O if (a==u)^(b==v)];
      if not M:continue
      aset={(a==u)for b,u,v in M};
      if len(aset)>1:hist['opposite-impossible']+=1;continue
      for mix in M:
       b0,u0,v0=mix
       opt=[]
       for b in B:
        for u,v in O:
         if a==u or b==v:continue
         opt.append((b,u,v))
       for k in (2,3):
        if k>n:continue
        for H in itertools.combinations(opt,k):
         hist['triples']+=1
         if not testchoice(a,B,O,mix,H,LB,TB,k,hist):continue
         hist['survives']+=1
         if maxout is None or len(outs)<maxout:outs.append([ti,list(T),L,a,B,mix,H])
 print(n,'raw',cnt,'orbits',len(orbs),'cut-orbits-unreduced',len(cut_counts),dict(hist),flush=True)
 Path(f'binary425-D416-harvest-complete-local-core-{n}.json').write_text(json.dumps({'width':n,'raw_spaces':cnt,'orbits':len(orbs),'cut_count':len(cut_counts),'hist':dict(hist),'survivors':outs},separators=(',',':'))+'\n')
if __name__=='__main__':
 for n in (2,3):run(n,None)
