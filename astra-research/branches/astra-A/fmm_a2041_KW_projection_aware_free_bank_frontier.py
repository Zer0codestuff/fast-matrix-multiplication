"""A2041: use exact free-bank width, not literal survival, as constructive
objective along physical rank-preserving rectangular 667 moves."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
import argparse,random,json,time
from fmm_a1991_KW_verify_projection_aware_archives import read
from fmm_a2027_KW_nonuniform_sections import restr,dyad,nullspace,components,tensor
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def enc(t):return [sum((int(z)%2)<<j for j,z in enumerate(v))for v in t]
def stamp(S):return tuple(sorted(tuple(t)for t in S))
def rankhint(S):
 return len(S)-sum(1 for t in S if not any((t[1]>>(7*i)&126)for i in range(6)))
def flip(S,h,i,j):
 u,v=S[i].copy(),S[j].copy();a,b=(h+1)%3,(h+2)%3
 assert u[h]==v[h]
 u[a]^=v[a];v[b]^=u[b]
 A=S.copy();A[i]=u;A[j]=v
 return [t for t in A if all(t)]
def plus(S,h,i,j):
 u,v=S[i].copy(),S[j].copy();w=u.copy()
 assert u[h]!=v[h]
 u[h]^=v[h];w[h]=v[h]
 A=S.copy();A[i]=u;A[j]=v;A.append(w)
 return A
def consolidate(S):
 while True:
  found=False
  for h in range(3):
   a,b=(h+1)%3,(h+2)%3;E={}
   for i,x in enumerate(S):
    k=(x[a],x[b])
    if k not in E:E[k]=i;continue
    j=E[k];S[j]=S[j].copy();S[j][h]^=x[h]
    S=[t for q,t in enumerate(S)if q!=i and all(t)]
    found=True;break
   if found:break
  if not found:return S
def moves(S):
 for h in range(3):
  B=defaultdict(list)
  for i,t in enumerate(S):B[t[h]].append(i)
  for L in B.values():
   for i,j in combinations(L,2):
    yield [h,i,j];yield [h,j,i]
def opt(S):
 T=list(restr(S,1,1))
 L=nullspace([dyad(t[0],t[1])for t in T]);C=components(L,T)
 J=[]
 for I,K in C:
  z=solve(I,K,T,2,limit=12000)
  if z is None:return None,None
  J.append(z)
 return [t for t in T if all(t)],J

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--steps',type=int,default=800)
 P.add_argument('--seconds',type=int,default=120)
 P.add_argument('--rng',type=int,default=2041)
 P.add_argument('--source',default='FMM-A1990-KW-proj-aware-19.txt')
 P.add_argument('--output',default='FMM-A2041-KW-rectangular-free-bank-frontier-result.json')
 Q=P.parse_args();rng=random.Random(Q.rng)
 B=[t for t in map(enc,read(Path(Q.source)))if all(t)]
 T,C=opt(B);start=len(T);best=start
 check=lambda F,p,cyc=False:tensor(F,6,6,p)=={(6*i+j,p*j+k):1<<((6*k+i)if cyc else(p*i+k))for i,j,k in product(range(6),range(6),range(p))}
 assert check(B,7)and check(T,6)
 M=Counter();H={stamp(B)};pool=[(B,[])]
 O=[];d0=rankhint(B)
 def score(S,P):
  nonlocal best
  M['attempted']+=1
  if rankhint(S)>d0+2:return False
  key=stamp(S)
  if key in H:return False
  H.add(key);M['distinct']+=1
  T,C=opt(S)
  if T is None:
   M['deferred large bank']+=1;return False
  r=len(T);M[f'optimum_{r}']+=1
  if r<=best and len(P)<60:
   if len(pool)<64:pool.append((S,P))
   elif rng.randrange(3)==0:pool[rng.randrange(len(pool))]=(S,P)
  if r<best:
   best=r;assert check(S,7)and check(T,6)
   W=dict(r=r,rect=len(S),literal_rigid=rankhint(S),path=P,cert=C);O.append(W);print('improved',W,flush=True)
   with Path(f'FMM-A2041-rng{Q.rng}-KW-projection-free-bank-r{r}-verified-F2.txt').open('x')as file:
    file.write(f'6 6 6 {r}\n')
    for u,v,w in T:
     z=sum((w>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2))
     file.write(' '.join(map(str,(u,v,z)))+'\n')
   with Path(f'FMM-A2041-rng{Q.rng}-rectangular-F2-parent-of-r{r}.json').open('x')as file:json.dump(S,file)
  return best<=152
 t0=time.monotonic();z0=list(moves(B));rng.shuffle(z0)
 print('starting',d0,start,'direct flips',len(z0),flush=True)
 for h,i,j in z0:
  if score(consolidate(flip(B,h,i,j)),[[h,i,j]]):break
 while best>152 and M['distinct']<Q.steps and time.monotonic()-t0<Q.seconds:
  S,P=rng.choice(pool);v=list(moves(S))
  if not v:continue
  if rng.randrange(3)==0 and len(S)<=len(B)+1:
   h,i,j=rng.randrange(3),rng.randrange(len(S)),rng.randrange(len(S))
   if i==j or S[i][h]==S[j][h]:continue
   S=plus(S,h,i,j);P=P+[[-1,h,i,j]];v=list(moves(S))
  h,i,j=rng.choice(v)
  score(consolidate(flip(S,h,i,j)),P+[[h,i,j]])
 R=dict(source=Q.source,seed=Q.rng,start=start,best=best,counts=M,improvements=O,elapsed=time.monotonic()-t0)
 print(R,flush=True)
 with Path(Q.output).open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
