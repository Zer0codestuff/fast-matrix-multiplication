"""Exact binary paired-space and literal rank-one slice proofs for A2017."""
from pathlib import Path
import itertools as it,json,math,subprocess
from collections import Counter
from fmm_a2017_KW25_binary_pin_frontier import enc,basis
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank

def bits(A):
 return sum(1<<j for j in A)

def tensor(F):
 W=set()
 for x in F:
  if all(x):W.symmetric_difference_update(it.product(*(inds(z)for z in x)))
 return W

def compact(W):
 d=[];z=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3
  D={}; K=sorted({i[h]for i in W});J=sorted({(i[a],i[b])for i in W});H={k:p for p,k in enumerate(J)}
  for t in W:D[t[h]]=D.get(t[h],0)^(1<<H[t[a],t[b]])
  E={};L=[]
  for k in K:
   x=D[k]
   while x:
    u=x.bit_length()-1
    if u not in E:E[u]=x;L.append(k);break
    x^=E[u]
  d.append(len(L));z.append({k:i for i,k in enumerate(L)})
 R={tuple(o[k]for o,k in zip(z,t))for t in W if all(k in o for o,k in zip(z,t))}
 return R,tuple(d)

def slices(W,d,h):
 a,b=(h+1)%3,(h+2)%3
 S=[0]*d[h]
 for t in W:S[t[h]]^=1<<(t[a]*d[b]+t[b])
 assert rank(S)==d[h]
 return S,d[a],d[b]

def wedge(W,d,h,p):
 a,b=(h+1)%3,(h+2)%3
 U=[bits(x)for x in it.combinations(range(d[h]),p)]
 V={bits(x):v for v,x in enumerate(it.combinations(range(d[h]),p+1))}
 P=[[]for _ in range(d[a])]
 for t in W:P[t[a]].append((1<<t[h],t[b]))
 return rank([sum(1<<(V[u|x]*d[b]+y)for x,y in l if not(u&x))
              for u in U for l in P])

def sparse(W,d,h,r):
 S,m,k=slices(W,d,h);s=r-1-d[h]
 if not (0<=s<=2 and m*k<=127 and max(m,k)<16 and len(S)<=16):return
 vals=[t for x in S for t in (x&((1<<64)-1),x>>64)]
 ss=' '.join(map(str,(len(S),m,k,s,*vals)))+'\n'
 P=subprocess.run(['./fmm_a2016_KW25_binary_wide_collisions'],input=ss,text=True,capture_output=True,check=True)
 head,*w=P.stdout.splitlines();info=list(map(int,head.split()))
 if info[-1]:return ['paired sparse',h,info]

def test(W,d,r):
 if max(d)>=r:return ['slice',max(d)]
 for h in range(3):
  for p in range(d[h]):
   c=math.comb(d[h]-1,p);x=math.comb(d[h],p)*d[(h+1)%3];y=math.comb(d[h],p+1)*d[(h+2)%3]
   if min(x,y)<=c*(r-1)or min(x,y)>2500:continue
   n=wedge(W,d,h,p)
   if n>c*(r-1):return ['Koszul',h,p,c,n]
 for h in sorted(range(3),key=lambda j:-d[j]):
  p=sparse(W,d,h,r)
  if p:return p
 return None

def rank1_slices(W,d,h):
 V,m,k=slices(W,d,h);S=[0];mask=(1<<k)-1
 for v in V:S += [x^v for x in S]
 for i,x in enumerate(S[1:],1):
  u=w=0
  for j in range(m):
   t=(x>>(j*k))&mask
   if not t:continue
   if w and t!=w:break
   u|=1<<j;w=t
  else:
   if u and w:yield i,u,w

def cut(W,h,v):
 p=(v&-v).bit_length()-1
 R={t for t in W if t[h]!=p}
 for t in W:
  if t[h]==p:R.symmetric_difference_update(tuple(j if a==h else k for a,k in enumerate(t))for j in inds(v^(1<<p)))
 return compact(R)

def check(W,d,r):
 P=test(W,d,r)
 if P:return P
 skip=set()
 for h in range(3):
  for i,u,v in rank1_slices(W,d,h):
   for j,w in [((h+1)%3,u),((h+2)%3,v)]:
    if (j,w) in skip:continue
    skip.add((j,w));Z,e=cut(W,j,w)
    p=test(Z,e,r-1)
    if p:return ['literal rank-one pin',h,i,j,w,p]
 return None

def main():
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2017-KW25-binary-pin-frontier-result.json'))
 O=[];tally=Counter()
 for row in A['unclosed']:
  i,j=row['I'];J=[]
  for u,v in sorted(enumerate(row['charts']),key=lambda z:len(z[1]['rest'])):
   F=K[u]+[S[i],S[j]];R=[F[l]for l in v['rest']];T,d=compact(tensor(R))
   p=check(T,d,len(R));J.append(dict(u=u,r=len(R),d=d,done=p))
   if p:break
  q=bool(J[-1]['done']);print([i,j],q,J,flush=True)
  O.append(dict(I=[i,j],done=q,charts=J));tally['closed'if q else'open']+=1
 with Path('FMM-A2018-KW25-binary-full-shell-result.json').open('x')as file:json.dump(dict(tally=tally,results=O),file,indent=2)
if __name__=='__main__':main()
