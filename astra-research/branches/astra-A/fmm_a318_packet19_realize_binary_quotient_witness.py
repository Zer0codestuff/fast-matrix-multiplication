"""Materialize and independently verify a successful 18-dyad quotient witness."""
from pathlib import Path
from itertools import product
import argparse,json,numpy as np
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def piv(vecs):
 J={}
 for x,c in vecs:
    for i,(v,s) in J.items():
       if x>>i&1:x^=v;c^=s
    if x:J[(x&-x).bit_length()-1]=x,c
 return J

def solve(J,x):
 z=0
 for i,(v,s) in J.items():
    if x>>i&1:x^=v;z^=s
 assert x==0
 return z

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('result',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];P=Z['packet'];K=Z['raw_pivots'];U=Z['dims'];A=[T[k] for k in 'uvw'];d=[len(v[0]) for v in A];B0=[int(l.split()[1]) for l in a.result.read_text().splitlines() if l.startswith('basis ')];assert B0 and len(B0)<len(P)
 C=piv([(v,1<<i) for i,v in enumerate(B0)]);assert len(C)==len(B0)
 V=[0]*len(B0)
 for i,x in enumerate(Z['image_rows']):
    y=solve(C,int(x,16))
    for z in inds(y):V[z]^=1<<i
 F=[]
 for i,x in enumerate(B0):
    rows=[(x>>(r*U[2]))&((1<<U[2])-1) for r in range(U[0])];v=next(v for v in rows if v);u=sum((1<<r) for r,t in enumerate(rows) if t);assert flat(u,v,U[2])==x;F.append([u,V[i],v]);
 J=[piv([(bits([X[r][i] for i in K[k]]),bits(X[r])) for r in P]) for k,X in enumerate(A)]
 L=[[[X[r][i] for i in range(d[k])] for r in range(R) if r not in P] for k,X in enumerate(A)]
 for t in F:
    if not all(t):continue
    for k,x in enumerate(t):
       y=solve(J[k],x);L[k].append([(y>>j)&1 for j in range(d[k])]);
 M=len(L[0]);assert M<=312
 Y=np.einsum('ri,rj,rk->ijk',*(np.array(X,dtype=np.int64) for X in A),optimize=False)&1
 W=np.einsum('ri,rj,rk->ijk',*(np.array(X,dtype=np.int64) for X in L),optimize=False)&1;assert np.array_equal(Y,W)
 with a.out.open('x') as q:json.dump(dict(n=T['n'],m=M,**{k:X for k,X in zip('uvw',L)}),q,separators=(',',':'));q.write('\n')
 print(dict(rank=M,packet_terms_old=len(P),packet_terms_new=M-R+len(P),target_coefficients=int(Y.size),exact_F2=True),flush=True)
if __name__=='__main__':main()
