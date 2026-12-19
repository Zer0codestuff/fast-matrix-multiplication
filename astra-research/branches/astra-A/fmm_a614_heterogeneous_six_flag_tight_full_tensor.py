"""Full cross-incidence and exact per-output matrix ranks under tight exterior projection."""
from itertools import product
from pathlib import Path
import argparse,collections,json
from fmm_a598_six_leaf_raw_global_exterior_replay import bits,xor,span,rem
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank

def main():
 P=argparse.ArgumentParser();P.add_argument('source',type=Path);P.add_argument('log',type=Path);P.add_argument('out',type=Path);P.add_argument('--cap',type=int,default=22);a=P.parse_args();L=a.source.read_text().splitlines();i=1;D={}
 while i<len(L):
  f,z,w,p,e,N=map(int,L[i].split());D[f]=(z,w,p,e,[tuple(map(int,t.split()))for t in L[i+1:i+1+N]]);i+=N+1
 Q={}
 for l in a.log.read_text().splitlines():
  if not l.startswith('PURE '):continue
  t,*V=l.split();f,o,k,s,n,*W=map(int,V);assert len(W)==2*n
  L0=[(W[2*i]<<64)|W[2*i+1]for i in range(n)]
  G=collections.defaultdict(list)
  for x in L0:
   p=[(x>>(s*j))&((1<<s)-1)for j in range(4)];v=sum(1<<j for j in range(4)if p[j]);u=next(q for q in p if q);assert all(q in (0,u)for q in p);G[v].append(u)
  Q[f,o]={b:list(span(X).values())for b,X in G.items()}
 R=[]
 for f in D:
  ds,dt,p,e,T=D[f];assert e==69
  def mon(u,v,w):return sum(u<<(ds*(4*i+j))for i,j in product(bits(w),bits(v)))
  K=xor(mon(*t)for t in T);U=Q[f,1];W=Q[f,0];E=sorted(set(U)&set(W));B=[];S=[]
  for b in E:
   I=list(product(U[b],W[b]));S.append(list(range(len(B),len(B)+len(I))));B.extend((u,b,w)for u,w in I)
  G,H=bx([mon(*t)for t in B]);q=coordinates(K,G);row=dict(id=f,span=len(G),basis_atoms=len(B),linear_possible=q is not None,parameters=len(H),output_lines=E,support_sizes=[(len(U[b]),len(W[b]))for b in E])
  if q is not None:
   U0=[[tuple((0,))for _ in []]for b in []];best=10000;sol=None
   if len(H)<=a.cap:
    for m in range(1<<len(H)):
     x=q^xor(H[j]for j in bits(m));tot=0;Rs=[]
     for b,J in zip(E,S):
      M=[0]*len(W[b]);h=len(M);
      for j,i0 in enumerate(J):
       if x>>i0&1:M[j%h]^=1<<(j//h)
      v=rank(M);tot+=v;Rs.append([b,v,M])
     if tot<best:best=tot;sol=Rs
    row.update(exact_min_projected_rank=best,matrices=sol,U=U,W=W)
  R.append(row);print({k:v for k,v in row.items()if k not in ('U','W','matrices')},flush=True)
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),grades=str(a.log),profiles=R,scope='Rank69 with at most 23 exterior summands of rank3 means both side spaces are exact. Combine only matching compressed factors. If full linear span survives, choose a basis for each allowed factor subspace, encode one coefficient matrix per output line, enumerate affine solutions and minimize sum of actual binary matrix ranks.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()
