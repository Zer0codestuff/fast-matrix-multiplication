"""Expand all normal Jacobian columns of the coupled rank-60 decomposition over F2."""
from pathlib import Path
from itertools import product
import argparse,json,hashlib
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix

def mulcols(A,x):
 return sum(((A[i]&x).bit_count()%2)<<i for i in range(len(A)))

def cols(u,v,w):
 return sum(1<<(27*24*i+24*j+k)for i,j,k in product(ix(u),ix(v),ix(w)))

def xsum(xs):
 z=0
 for x in xs:z^=x
 return z

def pureblock(x,d):
 occupied={i//d for i in ix(x)};assert len(occupied)==1;return next(iter(occupied))

def macro_V(i,x):return x<<(9*i)if i<3 else x|(x<<9)|(x<<18)

def quotientV(i,x):
 rows=[(x>>(9*p))&511 for p in range(3)]
 return x&~(511<<(9*i))if i<3 else (rows[0]^rows[2])|((rows[1]^rows[2])<<9)

def audit(M):
 R={};pair=[];N=[];L=[]
 for i in range(4):
  S=M[15*i:15*i+15];assert all(pureblock(u,6)==pureblock(w,6)==i for u,v,w in S);assert all(not quotientV(i,v)for _,v,_ in S);
  d=[]
  for a,b in [(0,1),(1,2),(2,0)]:
   d.append(rank(sum(1<<(27*j+k)for j,k in product(ix(z[a]),ix(z[b])))for z in S))
  assert d==[15]*3;pair.append(d)
  for u,v,w in S:
   for j in range(4):
    if i==j:continue
    for p in range(6):
     for m,n,z in [(j,i,cols(1<<(6*j+p),v,w)),(i,j,cols(u,v,1<<(6*j+p)))]:R.setdefault((m,n),[]).append(z);N.append(z)
   vv=[e for e in range(27)if (e//9!=(i if i<3 else 2))];assert len(vv)==18
   for e in vv:
    j=1<<e;z=cols(u,quotientV(i,j),w);L.append(z);R.setdefault((i,i),[]).append(z)
 val={str(pair):[len(Z),rank(Z)]for pair,Z in sorted(R.items())};assert all(k==r for k,r in val.values())
 raw=rank(N+L);assert raw==3240
 return dict(normal_dimensions=len(N)+len(L),normal_rank=raw,pair_column_ranks=pair,block_normal_ranks=val,tensor_sha256=hashlib.sha256(xsum(cols(*z)for z in M).to_bytes(1944,'little')).hexdigest())

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();L=list(map(int,a.source.read_text().split()));assert L[0]==60;M=list(zip(L[1::3],L[2::3],L[3::3]));A=audit(M)
 # Different exact GL2 inner gauges on the three nonconstant copies.
 P=[[1,2],[3,2],[1,3],[2,1]];Q=[[1,2],[1,3],[3,2],[2,1]];X=[]
 for i,(u,v,w) in enumerate(M):
  g=i//15;sh=6*g
  def tr(x,H):return sum(mulcols(H,(x>>(sh+2*j))&3)<<(sh+2*j)for j in range(3))
  X.append((tr(u,P[g]),v,tr(w,Q[g])))
 assert M!=X and xsum(cols(*z)for z in M)==xsum(cols(*z)for z in X)
 B=audit(X);assert A['tensor_sha256']==B['tensor_sha256'];print(A['normal_rank'],B['normal_rank'],sum(z!=w for z,w in zip(M,X)),flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),original=A,physical_inner_gauge=B,modified_factors=sum(z!=w for z,w in zip(M,X)),scope='Normal columns are the projections of derivatives to off-diagonal private U/W block pairs and to V/V_i on the diagonal. Counts include all 3240 transverse coordinates, not only gauge directions. Raw bitset expansion independent of normal-rank proof.'),f,indent=2);f.write('\n')
if __name__=='__main__':main()
