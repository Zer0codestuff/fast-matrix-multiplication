"""Exploit exact exterior-rank equality via individual and pairwise complementary projections."""
from pathlib import Path
from itertools import product,combinations
import argparse,collections,json,time
from fmm_a598_six_leaf_raw_global_exterior_replay import bits,xor,span,rem
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def board(T,din,dout):
 P={sum(1<<j for j in c):i for i,c in enumerate(combinations(range(4),2))};M=[0]*(4*din)
 for w,b,u in T:
  for i0 in range(4):
   for j in bits(b&~(1<<i0)):
    for p in bits(w):M[i0*din+p]^=u<<(dout*P[(1<<i0)|(1<<j)])
 return M,P

def poly(A,M,rhs):
 B={};K=[];U=[]
 for j,x in enumerate(A):
  y=x;c=1<<j
  while y:
   i=y.bit_length()-1
   if i not in B:B[i]=(y,c);break
   z,q=B[i];y^=z;c^=q
  if not y:K.append(c)
 q=0
 while rhs:
  i=rhs.bit_length()-1
  if i not in B:return []
  x,y=B[i];rhs^=x;q^=y
 X=[q]
 for z in K:X +=[q^z for q in list(X)]
 return [xor(M[j]for j in bits(z))for z in X]

def rawdata(source):
 L=source.read_text().splitlines();i=1;D={}
 while i<len(L):
  f,z,w,p,e,N=map(int,L[i].split());D[f]=(z,w,p,e,[tuple(map(int,t.split()))for t in L[i+1:i+1+N]]);i+=N+1
 return D

def puredata(log):
 Q={}
 for l in log.read_text().splitlines():
  if not l.startswith('PURE '):continue
  t,*V=l.split();f,o,k,s,n,*W=map(int,V);assert len(W)==2*n
  L0=[(W[2*i]<<64)|W[2*i+1]for i in range(n)]
  G=collections.defaultdict(list)
  for x in L0:
   p=[(x>>(s*j))&((1<<s)-1)for j in range(4)];v=sum(1<<j for j in range(4)if p[j]);u=next(q for q in p if q);assert all(q in (0,u)for q in p);G[v].append(u)
  Q[f,o]={b:list(span(X).values())for b,X in G.items()}
 return Q

def graph(C):
 n=len(C);G=[0]*n
 for i,j in combinations(range(n),2):
  (_,x,y),p,q=C[i];(_,a,b),r,s=C[j]
  if all(not ((z&k).bit_count()%2)for z,k in product(q,r))and all(not ((z&k).bit_count()%2)for z,k in product(s,p)):
   G[i]|=1<<j;G[j]|=1<<i
 return G
def clique(G,target,go,limit,seconds):
 n=len(G);best=[];visits=0;found=None;t=time.monotonic();done=False
 def visit(A,B):
  nonlocal visits,best,found,done
  visits+=1
  if time.monotonic()-t>seconds or visits>=limit:done=True;return
  if len(A)>len(best):best=A.copy()
  if len(A)==target:
   found=go(A)
   return
  order=[];color=[];p=0;B0=B
  while B0:
   p+=1;R=B0
   while R:
    q=R&-R;k=q.bit_length()-1;order.append(k);color.append(p);B0^=q;R&=~(q|G[k])
  for k,c in zip(reversed(order),reversed(color)):
   if len(A)+c<target:return
   visit(A+[k],B&G[k])
   if done or found is not None:return
   B&=~(1<<k)
 visit([],(1<<n)-1)
 return found,best,visits,done

def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('log',type=Path);P.add_argument('hetero',type=Path);P.add_argument('out',type=Path);P.add_argument('--seconds',type=int,default=60);a=P.parse_args();D=rawdata(a.source);Q=puredata(a.log);H=json.loads(a.hetero.read_text())['seeds'];R=[]
 for f in [60,62]:
  di,dj,p,e,T=D[f];assert e==69
  # Choose orientation with smaller image-factor pure kernels; this gives p=1 for both flags.
  flip=p==2
  if flip:T=[(u,b,w)for w,b,u in T];di,dj=dj,di
  M,J=board(T,di,dj);B,_=bx(M);assert len(B)==69
  UP=Q[f,int(flip)];WP=Q[f,1-int(flip)];Cand=[];CR=Counter0=collections.Counter()
  for b in sorted(set(UP)&set(WP)):
   piv=(b&-b).bit_length()-1;I=[j for j in range(4)if j!=piv]
   for o in range(1,1<<len(UP[b])):
    u=xor(UP[b][i]for i in bits(o));
    E=[xor(u<<(dj*J[(1<<i)|(1<<j)])for j in bits(b&~(1<<i)))for i in I]
    C=[coordinates(q,B)for q in E];assert all(x is not None for x in C)
    def row(w,j):return (w<<(di*j))^((w<<(di*piv))if b>>j&1 else 0)
    def form(w):return sum(((c&row(w,i)).bit_count()%2)<<(3*k+l)for k,i in enumerate(I)for l,c in enumerate(C))
    for w in poly([form(w)for w in WP[b]],WP[b],(1<<0)|(1<<4)|(1<<8)):
     assert w and form(w)==273
     Cand.append(((w,b,u),C,[row(w,j)for j in I]));CR[b]+=1
  def mon(w,b,u):return sum(w<<(di*(4*i+j))for i,j in product(bits(u),bits(b)))
  E0=xor(mon(*t)for t in T);C0=span(mon(*t)for t,_,_ in Cand);full_ok=not rem(C0,E0)
  seed=H[f//10];Raw=[(sum(((u>>(6*k))&15)<<(4*k)for k in range(4)),sum(((v>>(9*k))&63)<<(6*k)for k in range(3)),sum(((w>>(6*k))&15)<<(4*k)for k in range(4)))for u,v,w in seed['terms']]
  k0=f%10;other=[i for i in range(3)if i!=k0];
  if flip:other=other[::-1]
  assert [16 if j in (0,2)else 18 for j in other]==[di,dj];
  def dword(w,u):return sum(w<<(di*j)for j in bits(u))
  RawQ=[(t[other[0]],t[k0],t[other[1]])for t in Raw]
  Y=[xor(dword(w,u)for w,b,u in RawQ if b>>j&1)for j in range(16)]
  C1=span(dword(t[0],t[2])for t,_,_ in Cand);raw_pair_possible=all(not rem(C1,q)for q in Y)
  res=dict(id=f,flip=flip,candidates=len(Cand),by_output=dict(CR),collapsed_mixed_span=full_ok,original_pair_span_possible=raw_pair_possible,original_pair_span=len(C1))
  print(res,flush=True)
  if full_ok and raw_pair_possible:
   G=graph(Cand);res['edges']=sum(x.bit_count()for x in G)//2
   def accept(I):
    Z=[Cand[i][0]for i in I];assert xor(mon(*t)for t in Z)==E0
    P,H0=bx([dword(w,u)for w,b,u in Z]);assert len(P)==23 and not H0
    V=[coordinates(y,P)for y in Y];
    if any(v is None for v in V):return None
    S=[(w,sum(((v>>i)&1)<<j for j,v in enumerate(V)),u)for i,(w,b,u)in enumerate(Z)];assert coeff(S,di,16,dj)==coeff(RawQ,di,16,dj)
    R0=[]
    for z in S:
     t=[0]*3
     for j,x in zip(other[:1]+[k0]+other[1:],z):t[j]=x
     R0.append(t)
    return dict(projected=Z,actual=R0,clique=I)
   win,best,n,cap=clique(G,23,accept,1200000,a.seconds)
   res.update(win=win,best_clique=len(best),nodes=n,unfinished=cap)
   print({k:v for k,v in res.items()if k!='win'},flush=True)
  R.append(res)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),grades=str(a.log),profiles=R,scope='Tight rank69 and at most23 terms implies the individual rank-three exterior summands are mutually complementary projections after right-inverting the actual flattening. Test exact identity on each diagonal contribution, pairwise orthogonality, and reconstruct the original uncompressed slices on a successful clique.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
