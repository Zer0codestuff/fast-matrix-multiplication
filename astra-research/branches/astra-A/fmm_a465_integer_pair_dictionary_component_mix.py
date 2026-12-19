"""Mix freely assigned opposite words over Z using exact checks on a pooled signed dyad dictionary."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
from fractions import Fraction
import argparse,json,time,random
from flint import fmpq_mat

PR=65537

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('variants',type=Path,nargs='+');p.add_argument('--pair',choices=['uv','vw','wu'],default='vw');p.add_argument('--seconds',type=int,default=48);p.add_argument('--cap',type=int,default=60);a=p.parse_args();start=time.monotonic();Z=json.loads(a.seed.read_bytes());n=Z['n'];m=Z['m'];u,v=map('uvw'.index,a.pair);w=3-u-v;dim=[len(Z[k][0])for k in 'uvw'];sources=[a.seed]+a.variants
 def canon(x):
  x=tuple(map(int,x));assert any(x) and all(t in (-1,0,1)for t in x);s=next(t for t in x if t);return tuple(s*t for t in x),s
 def read(path):
  z=json.loads(path.read_bytes());assert z['n']==n and z['m']==m
  R={}
  for t in zip(*(z[k]for k in 'uvw')):
   x,s=canon(t[u]);y,r=canon(t[v]);p=(x,y);g=tuple(s*r*int(k)for k in t[w]);assert p not in R;R[p]=g
  return R
 D=[read(p)for p in sources];P0=list(D[0]);K=set().union(*(set(q)for q in D));K0=set(K)
 # Signed closure by one common-factor addition/subtraction. These atoms are known exact span members, not proposals of rank-one sums without a common factor.
 for mode in (0,1):
  Q=defaultdict(list)
  for x in sorted(K0):Q[x[mode]].append(x[1-mode]);
  for x,F in Q.items():
   if len(F)>48:continue
   for y,z in combinations(F,2):
    for g0 in (-1,1):
     q=tuple(u+g0*v for u,v in zip(y,z));
     if any(q) and max(map(abs,q))<=1:
      q,s=canon(q);K.add((q,x)if mode else (x,q))
   if len(K)>3500:break
  if len(K)>3500:break
 P=P0+sorted(K-set(P0));idx={p:i for i,p in enumerate(P)}
 def dense(pair):return {i*dim[v]+j:a*b for i,a in enumerate(pair[0])if a for j,b in enumerate(pair[1])if b}
 Y=[dense(k)for k in P];B={};D0=list(range(len(P)))
 def root(x):
  while x!=D0[x]:x=D0[x]
  return x
 def sub(a,b,s):
  for j,x in b.items():
   y=(a.get(j,0)-s*x)%PR
   if y:a[j]=y
   elif j in a:del a[j]
 for i,d in enumerate(Y):
  x={j:t%PR for j,t in d.items()};h={i:1}
  while x:
   q=min(x);r=x[q]
   if q not in B:
    f=pow(r,-1,PR);B[q]=({j:t*f%PR for j,t in x.items()},{j:t*f%PR for j,t in h.items()});break
   b,c=B[q];sub(x,b,r);sub(h,c,r)
  if not x:
   ids=list(h);s=root(ids[0]);
   for j in ids[1:]:D0[root(j)]=s
 C=defaultdict(list)
 for i in range(len(P)):C[root(i)].append(i)
 def tensor(W):
  J={}
  for i,t in W.items():
   for j,x in Y[i].items():
    for k,g in enumerate(t):
     if g:
      p=j,k;y=J.get(p,0)+x*g;
      if y:J[p]=y
      elif p in J:del J[p]
  return J
 O=[{idx[p]:g for p,g in q.items()}for q in D];baseline=O[0];target=tensor(baseline);R=[];options=[];witness=None;ct=Counter()
 for k,L in sorted(C.items(),key=lambda z:len(z[1])):
  if time.monotonic()-start>a.seconds*.82:break
  A={j:baseline[j]for j in L if j in baseline};t=len(A);truth=tensor(A);choices=[A]
  for i,x in enumerate(O[1:],1):
   W={j:x[j]for j in L if j in x};
   if tensor(W)==truth and W not in choices:choices.append(W);ct['exact-source-swaps']+=1
   elif tensor(W)!=truth:ct['unmatched-modular-split']+=1
  if t<=20 and t>0 and len(L)>t:
   U=sorted({j for i in L for j in Y[i]});table={u:i for i,u in enumerate(U)}
   def solve(K0):
    t0=len(K0);H={};pivot=[]
    for j in U:
     x={k:Y[i].get(j,0)%PR for k,i in enumerate(K0)if Y[i].get(j,0)}
     while x:
      k=min(x);c=x[k]
      if k not in H:
       iv=pow(c,-1,PR);H[k]={j0:b*iv%PR for j0,b in x.items()};pivot.append(j);break
      sub(x,H[k],c)
     if len(pivot)==t0:break
    if len(pivot)<t0:return None
    X=fmpq_mat([[Y[i].get(j,0)for i in K0]for j in pivot]);R=fmpq_mat([[truth.get((j,k),0)for k in range(dim[w])]for j in pivot]);
    W=X.solve(R);a0={}
    for i,j in enumerate(K0):
     vals=tuple(str(W[i,k])for k in range(dim[w]));
     if any('/'in x for x in vals):return None
     vs=tuple(map(int,vals));
     if any(vs):a0[j]=vs
    if tensor(a0)!=truth:return None
    return a0
   replacements=sorted((j for j in L if j not in baseline),key=lambda j:(P[j] in K0,j));N=0
   for i in replacements[:24]:
    if N>=a.cap or time.monotonic()-start>a.seconds*.82:break
    for j in A:
     if N>=a.cap:break
     N+=1;V=solve(sorted((set(A)-{j})|{i}));
     if V is not None and V not in choices:choices.append(V);ct['exact-integer-single-exchanges']+=1
  if len(choices)>1:
   choices.sort(key=lambda x:(len(x),max((abs(j)for v in x.values()for j in v),default=0),sum(sum(g!=0 for g in P[i][u0])-1 for i in x for u0 in range(2))+sum(sum(v!=0 for v in q)-1 for q in x.values()),-sum(i not in A for i in x)))
   options.append((k,A,choices));R.append(dict(component=k,size=len(L),baseline=t,exact_options=len(choices),minimum=len(choices[0]),integer_heights=sorted({max((abs(j)for v in x.values()for j in v),default=0)for x in choices})))
 S0=[];rng=random.Random(465);U0=[]
 for it in range(8 if options else 0):
  H0=baseline.copy()
  for k,o,Q in options:
   j=(0 if it==0 else len(Q)-1 if it==1 else rng.randrange(len(Q)));W=Q[j];
   for i in o:del H0[i]
   H0.update(W)
  if len(H0)>m:continue
  h=tuple(sorted(H0.items()));
  if h in U0:continue
  U0.append(h);assert tensor(H0)==target;X=[]
  for i,g in sorted(H0.items()):
   q=[None]*3;q[u],q[v]=P[i];q[w]=g;X.append(q)
  height=max(abs(v0)for q in X for p in q for v0 in p);f=a.out.with_name(a.out.stem+f'-Z-RANK{len(X)}-VAR-{it:02}.json');
  with f.open('x')as fp:json.dump(dict(n=n,m=len(X),**{c:[list(z[j])for z in X]for j,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n')
  z=dict(path=str(f),rank=len(X),height=height,changed_pairs=sum(i not in baseline for i in H0),changed_opposite=sum(i in baseline and baseline[i]!=g for i,g in H0.items()),raw_add=sum(sum(bool(t)for t in r)-1 for q in X for r in q));S0.append(z)
  if len(X)<m:witness=z;break
 with a.out.open('x')as f:json.dump(dict(sources=list(map(str,sources)),pair=a.pair,dictionary=len(P),signed_dictionary_original=len(K0),modular_span_rank=len(B),component_options=R,results=S0,summary=ct,witness=witness,elapsed=time.monotonic()-start,scope='Finite positive-only integer recombination. Modular elimination only suggests partitions and invertible pivot coordinates. Every combined component target and every saved full exact tensor is then checked over Z; two-scheme swaps or integer coefficient single replacements are considered. No rank lower is inferred from absence of a witness.'),f,indent=2);f.write('\n')
 print(dict(pair=a.pair,dictionary=len(P),options=len(options),summary=ct,new_variants=len(S0),witness=witness,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
