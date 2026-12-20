"""Finite exact F2 boundary reductions from the integral c411 rational chart (no lift-to-Z claim)."""
from itertools import product
from collections import Counter,defaultdict
from random import Random
from fractions import Fraction
from pathlib import Path
import json,time,sys
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from five_cut_transport import ROOT
from F175_r45_independent_receiver_atlas import p

def bits(x):
 while x:
   y=x&-x;yield y.bit_length()-1;x^=y
def mul(x,y):
 z=0
 for i in bits(x):z^=y<<i
 return z
def outer(x,y,d):
 z=0
 for i in bits(x):z^=y<<(i*d)
 return z
def ord(x):return (x&-x).bit_length()-1
def series(nx,dx,l):
    v=ord(dx);ux=ord(nx);x=nx>>ux;d=dx>>v;R=0
    for i in range(l+1):
       R^=((x>>i)&1)<<i;x^=((x>>i)&1)*(d<<i)
    return ux-v,R
def basis(columns):
 D={}
 for i,x in enumerate(columns):
    v=1<<i
    while x:
       k=x.bit_length()-1
       if k not in D:D[k]=(x,v);break
       a,b=D[k];x^=a;v^=b
 return D
def solve(D,x):
 y=0
 while x:
    k=x.bit_length()-1
    if k not in D:return None
    a,b=D[k];x^=a;y^=b
 return y
def packet_rank_matrix(M,C):
 R=[];mx=M.bit_length();B0=(1<<C)-1
 for i in range((mx+C-1)//C):R.append((M>>(i*C))&B0)
 D=basis(R);return len(D)

def run(cert,count,cap):
 tt=time.perf_counter();J=json.load(open(cert));assert J['exact'];q,X=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,X);d=[q[j]*q[(j+1)%3]for j in range(3)];A,B,C=d;n=len(T)
 cv=lambda L:tuple(tuple(e)for e,w in L if w!='0' and Fraction(w).numerator%2)
 assert all(Fraction(w).denominator%2 for k in ('numerators','denominators')for L in J[k]for e,w in L)
 P0=list(map(cv,J['numerators']));R0=list(map(cv,J['denominators']));U=list(dict.fromkeys(P0+R0));ix={a:i for i,a in enumerate(U)};T0=[(ix[a],ix[b])for a,b in zip(P0,R0,strict=True)];den={b for a,b in T0}
 G=defaultdict(list)
 for i,W in enumerate(T):
    L=W[0].entries();s=next(w for w in L if w);assert Fraction(str(s)).denominator%2 and Fraction(str(s)).numerator%2
    G[tuple(w/s for w in L)].append(i)
 GG=list(G.values());ig={i:g for g,L in enumerate(GG)for i in L};sz=A*len(GG);off=B+C
 assert len(T0)==sz+n*off
 Q0=[[0]*d[j]for j in range(3)]
 for a,b,c in product(*map(range,q)):
    s=(a*q[1]+b,b*q[2]+c,c*q[0]+a)
    for j in range(3):
      k,h=[i for i in range(3)if i!=j];Q0[j][s[j]]^=1<<(s[k]*d[h]+s[h])
 want=0
 for a,b,c in product(*map(range,q)):want^=1<<(((a*q[1]+b)*B+b*q[2]+c)*C+c*q[0]+a)
 def material(V,record):
    w=0
    for a,b,c in V:w^=outer(a,outer(b,c,C),B*C)
    assert w==want
    name=p/f'F294-3x3x9-m{len(V)}-F2-EXACT-BOUNDARY.json';name.write_text(json.dumps(dict(record,shape=q,field='F2',terms=[[list(bits(a))for a in R]for R in V],exact_coefficients=6561),indent=2)+'\n')
    print('FOUND',record,'rank',len(V),name.name,flush=True)
 def emu(W):
    L=[sum(1<<j for j,y in enumerate(U)if y is not None and y==min(Z for Z in U if Z is not None))if any(y is not None for y in U)else 0 for U in W]
    return L
 def loc(V,pad):
    Z=defaultdict(int)
    for i,(a,b)in enumerate(V):
       if a==0:continue
       v,W=series(a,b,pad)
       for j in bits(W):Z[v+j]^=1<<i
    return Z
 def mat_terms(Y,a):
    T=[];M=Y;C0=(1<<C)-1
    while M:
       i=(M.bit_length()-1)//C;w=(M>>(i*C))&C0;b0=0
       for j in range(B):
          if ((M>>(j*C+w.bit_length()-1))&1):b0|=1<<j
       M^=outer(b0,w,C);T.append((a,b0,w))
    return T
 rng=Random(294);cnt=Counter();best=63
 rr=list(range(1024));rng.shuffle(rr)
 for j,x0 in enumerate(rr[:cap]):
    for trial in range(count):
       x1=rng.randrange(1024);x2=rng.randrange(1024)if trial else 0
       a=[((x0>>i)&1)|(((x1>>i)&1)<<1)|(((x2>>i)&1)<<2)for i in range(10)]
       aa=[[1,v,mul(v,v),mul(mul(v,v),v),mul(mul(v,v),mul(v,v)),mul(mul(v,v),mul(mul(v,v),v))]for v in a]
       D0={};V=[]
       for R in U:
          q0=0
          for e in R:
             w=D0.get(e)
             if w is None:
                w=1
                for i,k in enumerate(e):
                   if k:w=mul(w,aa[i][k])
                   if not w:break
                D0[e]=w
             q0^=w
          V.append(q0)
       if any(not V[i]for i in den):cnt['line lies in divisor']+=1;continue
       if all(V[i]&1 for i in den):cnt['regular skipped by integral unit theorem']+=1;continue
       frac=[(V[a],V[b])for a,b in T0];VX=[ord(a)-ord(b)if a else None for a,b in frac]
       AA=[emu([VX[g*A:(g+1)*A],VX[sz+i*off:sz+i*off+B],VX[sz+i*off+B:sz+(i+1)*off]])for i,g in sorted(ig.items())]
       for a0 in range(3):
          i,k=[r for r in range(3)if r!=a0];cols=[outer(L[i],L[k],d[k])for L in AA];R=basis(cols);cnt[('receiver',a0,len(R))]+=1
          if len(R)>=best:continue
          H=[solve(R,target)for target in Q0[a0]]
          if any(v is None for v in H):continue
          X0=[r[:]for r in AA]
          for i,R in enumerate(X0):
             R[a0]=sum(1<<j for j,w in enumerate(H)if (w>>i)&1)
          X0=[U for U in X0 if all(U)];best=len(X0)
          material(X0,dict(endpoint=x0,dir1=x1,dir2=x2,method='primitive receiver',leg=a0))
       W=[(0,(0,))]*0;S0=defaultdict(int);terms=[]
       pad=20
       Cr=[loc(frac[g*A:(g+1)*A],pad)for g in range(len(GG))]
       W1=[loc(frac[sz+i*off:sz+i*off+B],pad)for i in range(n)]
       W2=[loc(frac[sz+i*off+B:sz+(i+1)*off],pad)for i in range(n)]
       for g,L in enumerate(GG):
          if not Cr[g]:continue
          z0=min(Cr[g])
          R=defaultdict(int)
          for i in L:
             for a,b in W1[i].items():
                if a+min(W2[i],default=100)+z0>0:continue
                for c,d0 in W2[i].items():
                   if a+c+z0<=0:R[-a-c]^=outer(b,d0,C)
          for a,b in Cr[g].items():
             if a in R and b:S0[b]^=R[a]
       r0=sum(packet_rank_matrix(M,C)for M in S0.values());cnt[('finite part rank',r0)]+=1
       if r0<best:
          Z=[]
          for b,M in S0.items():Z.extend(mat_terms(M,b))
          assert len(Z)==r0
          best=r0;material(Z,dict(endpoint=x0,dir1=x1,dir2=x2,method='finite part merge'))
    if j%128==0:print('checked',j+1,'best',best,time.perf_counter()-tt,flush=True)
 out=dict(source=J['source'],field='F2',endpoints=min(cap,1024),paths_per=count,stats=[[list(a)if isinstance(a,tuple)else a,b]for a,b in cnt.items()],best=best,seconds=time.perf_counter()-tt,
    scope='Finite F2 directions over integral c411 chart; receiver span and finite constant-part regrouping checked exactly over F2. Does not imply rank over Q/Z or cover higher polynomial paths.')
 (p/f'F294-C411-F2-BOUNDARY-EXACT-{count}-{cap}.json').write_text(json.dumps(out,indent=2)+'\n');print({a:b for a,b in out.items()if a!='stats'},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
