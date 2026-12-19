"""Combine independent one-line and pure Koszul pair supports only under common output mask."""
from pathlib import Path
from itertools import product
import argparse,collections,json
from fmm_a598_six_leaf_raw_global_exterior_replay import bits,xor,span,rem
def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('log',type=Path);P.add_argument('out',type=Path);a=P.parse_args();L=a.source.read_text().splitlines();i=1;D={}
 while i<len(L):
  f,z,w,p,e,N=map(int,L[i].split());D[f]=(z,w,p,e,[tuple(map(int,t.split()))for t in L[i+1:i+1+N]]);i+=N+1
 Q={}
 for l in a.log.read_text().splitlines():
  if not l.startswith('PASS '):continue
  t,*V=l.split();f,o,r,k,s,n,*W=map(int,V);assert len(W)==2*n
  L0=[(W[2*i]<<64)|W[2*i+1]for i in range(n)]
  G=collections.defaultdict(list)
  for x in L0:
   p=[(x>>(s*j))&((1<<s)-1)for j in range(5)];v=sum(1<<j for j in range(5)if p[j]);u=next(q for q in p if q);assert all(q in (0,u)for q in p);G[v].append(u)
  Q[f,o,r,k]={b:list(span(X).values())for b,X in G.items()}
 R=[]
 for f in [16]:
  ds,dt,p,e,T=D[f];assert e==151
  def mon(u,v,w):return sum(u<<(ds*(5*i+j))for i,j in product(bits(w),bits(v)))
  K=xor(mon(*t)for t in T)
  for (i,u,r0,j),L0 in Q.items():
   if i!=f or u!=0:continue
   for (j0,v,r1,k),L1 in Q.items():
    if j0!=f or v!=1 or r0+r1>5:continue
    U=L1;W=L0;E=set(U)&set(W)
    B=[mon(u,b,w)for b in E for u,w in product(U[b],W[b])];S=span(B);r=rem(S,K)
    R.append(dict(id=f,slots=[j,k],dimensions=[r0,r1],output_lines=sorted(E),rank=len(S),basis_atoms=len(B),matches=not r))
 print(R,flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),grades=str(a.log),profiles=R,scope='For rank151 with at most 26 rank-six exterior summands, the two extension dimensions sum to at most five. Pair dictionaries on the two sides are compatible only via the same four-bit compressed mode direction. Test actual raw tensor in all resulting linear spans.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
