"""Exact simultaneous repeated-factor GL rebases on the new 6x6x6 seed.
A block coefficient kernel is tested for split semisimplicity; trim and
check expansion before admitting any true lower-rank formula."""
import collections as co,itertools as it,json,time,random
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
from fmm_a1237_portal_native_shears import ray,add
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor
from fmm_a270_same_factor_simultaneous_semisimple import rank_lower_lemma

def read(p):
 raw=list(map(Q,Path(p).read_text().split()));m,n,p,k=map(int,raw[:4]);assert (m,n,p)==(6,6,6)
 A=raw[4:];assert len(A)==k*108
 return [[{i:z for i,z in enumerate(A[(h*k+j)*36:(h*k+j+1)*36])if z}for h in range(3)]for j in range(k)]
def dims(M):
 B=sp.Matrix(M);ch=B.charpoly().as_poly()
 return ch.degree()==len(B.eigenvals()) if B.rows<=4 else sp.gcd(ch,ch.diff()).degree()==0
def rebase(S,G,h,EI):
 L=[];a,b=(h+1)%3,(h+2)%3
 for (key,I),(M,lam)in zip(G,EI):
  V=M.inv().T
  for i,t in enumerate(I):
   W=[{}, {}, {}];W[h]=dict(key)
   for j,l in enumerate(I):
    z=S[l][h][key[0][0]]
    if M[j,i]:add(W[a],S[l][a],Q(str(M[j,i]))*z)
    if V[j,i]:add(W[b],S[l][b],Q(str(V[j,i])))
   assert all(W);L.append(W)
 return L
def loadK(S,h):
 g=co.defaultdict(list);a,b=(h+1)%3,(h+2)%3
 for i,t in enumerate(S):g[ray(t[h])].append(i)
 G=list(g.items());C=[];I0=[]
 for key,I in G:
  J=[S[i][a]for i in I];L=[S[i][b]for i in I]
  assert not dependencies(J)[1]and not dependencies(L)[1]
  for x,y in it.product(range(len(I)),repeat=2):
   if x==y:I0.append(len(C))
   u=outer(J[x],L[y]);c0=S[I[x]][h][key[0][0]];C.append({k:c0*v for k,v in u.items()})
 _,K=dependencies(C)
 assert not dependencies([C[i]for i in I0])[1]
 return G,C,K
def sample(K):
 for k in K:yield k
 for a,b in it.combinations(K,2):
  for c in (-3,-2,-1,1,2,3):
   d=a.copy();add(d,b,c)
   yield d
 if len(K)>2:
  rr=random.Random(1988)
  for _ in range(800):
   d={}
   for k in K:
    t=rr.randrange(-2,3)
    if t:add(d,k,t)
   if d:yield d
def mtx(G,d):
 L=[];t=0
 for _,I in G:
  n=len(I);L.append([[sp.Rational(d.get(t+i*n+j,0))for j in range(n)]for i in range(n)])
  t+=n*n
 return L
def main():
 P=sorted(Path('.').glob('FMM-A1986-KauersWood-improved-*.txt'))
 P=[*P,Path('FMM-A1986-KauersWood-restricted-r156-seed.txt')];R=[];best=999
 deadline=time.monotonic()+70
 for q in P:
  S=read(q);F=shorten(S);old=tensor(S);assert tensor(F)==old
  for h in range(3):
   G,C,K=loadK(F,h);tested=success=0
   print(q,h,len(F),co.Counter(len(I)for _,I in G),'kernel',len(K),flush=True)
   for d in sample(K):
    if time.monotonic()>deadline:break
    tested+=1
    V=mtx(G,d);L=rank_lower_lemma(V)
    if L is None:continue
    U=rebase(F,G,h,L);assert tensor(U)==old
    T=shorten(U);assert len(T)<len(F) and tensor(T)==old
    success+=1;print('exact improved',len(F),len(T),q,h,flush=True)
    if len(T)<best:
     best=len(T)
     with Path(f'FMM-A1988-KauersWood-spectral-r{best}-candidate.json').open('x')as file:
      json.dump(dict(rank=best,formula=[[[[i,str(x)]for i,x in sorted(v.items())]for v in f]for f in T]),file)
    break
   R.append(dict(seed=str(q),mode=h,pre=len(S),short=len(F),groups=co.Counter(len(I)for _,I in G),planes=len(C),kernel=len(K),tested=tested,success=success))
 with Path('FMM-A1988-KauersWood-spectral-pilot-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
