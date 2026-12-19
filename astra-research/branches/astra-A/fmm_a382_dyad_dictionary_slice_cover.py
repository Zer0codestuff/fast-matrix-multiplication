"""Exact GF(2) slice-space cover in a finite union of rank-one dyad dictionaries.
The output factor values can all change; this is not a trade between listed triples.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter, defaultdict
import argparse, json, time
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def load(p):
 J=json.loads(p.read_bytes())
 if 'genuine' in J:return (tuple(map(tuple,z['scheme'])) for z in J['genuine'])
 return [tuple(tuple(bits(w) for w in t) for t in zip(*(J[k] for k in 'uvw')))]

def rbasis(B,x):
 while x:
  k=x.bit_length()-1
  if k not in B:B[k]=x;return True
  x^=B[k]
 return False

def coord_base(X):
 B={}
 for x in X:
  y=x
  if not y:continue
  q=0
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=(x,q^(1<<len(B)));break
   b,u=B[k];x^=b;q^=u
 def project(x):
  q=0
  while x:
   k=x.bit_length()-1;b,u=B[k];x^=b;q^=u
  return q
 return len(B),project

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('schemes',nargs='+',type=Path);p.add_argument('--pair',default='uv',choices=['uv','vw','wu']);p.add_argument('--seconds',type=int,default=30);p.add_argument('--profile-only',action='store_true');p.add_argument('--augmentation',action='append',type=Path,default=[]);p.add_argument('--case-limit',type=int,default=60);a=p.parse_args();start=time.monotonic()
 J=json.loads(a.seed.read_bytes());n=J['n'];m=J['m'];dim=[n[i]*n[(i+1)%3]for i in range(3)];u,v=map('uvw'.index,a.pair);w=3-u-v
 seed=load(a.seed)[0];D={};W={};G={};N=[];parent=[];sources=[]
 def root(z):
  while z!=parent[z]:parent[z]=parent[parent[z]];z=parent[z]
  return z
 def new(pair,weight=0):
  if pair in D:return
  i=len(D);D[pair]=i;parent.append(i)
  if weight:W[i]=weight
  x=flat(*pair,dim[v]);h=1<<i
  while x:
   k=x.bit_length()-1
   if k not in G:G[k]=(x,h);break
   y,q=G[k];x^=y;h^=q
  if not x:
   for j in inds(h^(1<<i)):parent[root(j)]=i
   N.append(h)
 for z in seed:new((z[u],z[v]),z[w])
 assert len(D)==m==len(G)
 for f in a.schemes:
  z0=len(D);S=0
  for T in load(f):
   assert len(T)==m
   for t in T:
    if t[u] and t[v]:new((t[u],t[v]))
   S+=1
  sources.append(dict(file=str(f),schemes=S,new_dyads=len(D)-z0))
 additions=[]
 for f in a.augmentation:
  Q=json.loads(f.read_bytes());assert Q['pair']==a.pair;z0=len(D)
  for x,y in Q['extra_dyads']:assert 0<x<1<<dim[u] and 0<y<1<<dim[v];new((x,y))
  additions.append(dict(file=str(f),new_dyads=len(D)-z0))
 C=defaultdict(list);K=defaultdict(list)
 for i in D.values():C[root(i)].append(i)
 for h in N:K[root(h.bit_length()-1)].append(h)
 U=list(D);stats=Counter();profile=[];open0=[];cover=None
 for k,L in C.items():
  d=len(K[k]);rank=len(L)-d;t=sum(j in W for j in L);r,wcoord=coord_base(W.get(j,0) for j in L)
  if r==t:method='flattening'
  else:
   H={j:0 for j in L}
   for q,h in enumerate(K[k]):
    for j in inds(h):H[j]^=1<<q
   F=defaultdict(Counter)
   for j in L:F[H[j]][wcoord(W.get(j,0))]+=1
   zero_bound=F.pop(0,{}).get(0,0)+sum(max(Y.values())for Y in F.values())
   if zero_bound<=len(L)-t:method='independent-label-multiplicity'
   else:method='open';open0.append((len(L),d,k,t,r,zero_bound,H))
  stats[method]+=1
  profile.append(dict(cols=len(L),nullity=d,baseline=t,output_rank=r,method=method,component=k,zero_bound=zero_bound if r<t else None))
 for l,d,k,t,r,bound,H in sorted(open0):
  if a.profile_only or a.case_limit<=0 or time.monotonic()-start>a.seconds:break
  a.case_limit-=1;left=min(9,a.seconds-(time.monotonic()-start));L=C[k]
  from z3 import Bool, Not, Or, Xor, Solver, PbLe, sat, unsat, is_true
  S=Solver();S.set(timeout=max(100,int(1000*left)));r2,wcoord=coord_base(W.get(j,0)for j in L);assert r2==r
  X=[[Bool('x_%s_%s'%(i,j))for j in range(r)]for i in range(d)];F=defaultdict(Counter);expected={j:wcoord(W.get(j,0))for j in L}
  for j in L:F[H[j]][expected[j]]+=1
  def xor(A):
   if len(A)==1:return A[0]
   s=len(A)//2;return Xor(xor(A[:s]),xor(A[s:]))
  Z=[];forced=sum(F.pop(0,{}).values())-sum(H[j]==0 and expected[j]==0 for j in L)
  for h,Y in F.items():
   g=[xor([X[i][q]for i in inds(h)])for q in range(r)];
   for z,ct in Y.items():Z.append((Or(*[Not(g[q])if (z>>q)&1 else g[q]for q in range(r)]),ct))
  S.add(PbLe(Z,t-1-forced));R=S.check();e=next(x for x in profile if x['component']==k);e['solver']=str(R);e['solver_timeout_s']=round(left,3)
  if R==unsat:stats['sat-unsat']+=1
  elif R==sat:
   M=S.model();Q=[sum(1<<j for j,x in enumerate(g)if is_true(M.eval(x,model_completion=True)))for g in X]
   R0={wcoord(W.get(j,0)):W.get(j,0)for j in L}
   B0={}
   for word,p0 in R0.items():
    h=word;x=p0
    while h:
     q=h.bit_length()-1
     if q not in B0:B0[q]=(h,x);break
     b,y=B0[q];h^=b;x^=y
    if not h:assert not x
   def lift(h):
    x=0
    while h:
     k0=h.bit_length()-1;b,y=B0[k0];h^=b;x^=y
    return x
   weights={j:W[j]for j in W if root(j)!=k};
   for j in L:
    h=expected[j]
    for i in inds(H[j]):h^=Q[i]
    if h:weights[j]=lift(h)
   assert len(weights)<m
   def tensor(V):
    Y=[0]*dim[w]
    for t0 in V:
     h=flat(t0[u],t0[v],dim[v]);
     for j in inds(t0[w]):Y[j]^=h
    return Y
   T=[]
   for j,g in weights.items():
    t0=[0]*3;t0[u],t0[v]=U[j];t0[w]=g;T.append(t0)
   assert tensor(seed)==tensor(T)
   f=a.out.with_name(a.out.stem+'-BINARY-RANK312.json');
   with f.open('x')as q:json.dump(dict(n=n,m=len(T),**{c:[[t[i]>>j&1 for j in range(dim[i])]for t in T]for i,c in enumerate('uvw')}),q,separators=(',',':'));q.write('\n')
   cover=dict(rank=len(T),path=str(f),component=k);break
  else:stats['solver-unknown']+=1
  print(dict(component=k,size=l,d=d,t=t,r=r,status=str(R),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x')as q:json.dump(dict(source=str(a.seed),pair=a.pair,dictionary=len(D),rank=len(G),nullity=len(N),sources=sources,augmentations=additions,stats=stats,components=sorted(profile,key=lambda x:(-x['cols'],x['component'])),witness=cover,elapsed=time.monotonic()-start,scope='Finite dyad dictionary exact column-space covering. Fundamental circuits split the column matroid into direct-sum components. Linear coordinate compression of shared output words loses no solution; the same kernel row can take only one output word. Each solved component admits the displayed exact lower bound, but open and unknown components are not ruled out.'),q,indent=2);q.write('\n')
 print(dict(pair=a.pair,dictionary=len(D),rank=len(G),stats=stats,largest=sorted([(j[0],j[1],j[3],j[4])for j in open0],reverse=True)[:12],witness=cover,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
