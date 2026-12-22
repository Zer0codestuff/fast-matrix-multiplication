#!/usr/bin/env python3
"""Compare differential packet arcs of the four distinguished core tetrads."""
from itertools import product
from pathlib import Path
import numpy as np,json
from verify_D873_DPS48_full_tangent import raw,mod
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def main():
 P=1009
 T,ds,J=raw();J=J.astype(np.int64)
 O=json.loads(Path('audit-D876-LiWangHu-accurate-orbit-match.json').read_bytes())['term_permutation']
 TS=[[4,17,34,40],[9,25,28,35],[12,19,22,32],[15,38,44,48]]
 TS=[[O[i-1]for i in g]for g in TS]
 assert sorted(sum(TS,[]))==list(range(32,48))
 def R(A):
    a=1
    for _ in A.shape:a*=_
    return mod(A.reshape((A.shape[0],a//A.shape[0]))%P,P)
 rec={}
 arrows=[]
 for a in range(5):
    I=[i for b,S in enumerate(TS)if a!=b for i in S]
    S=[]
    for i,k in product(I,range(3)):
      J0=[j for j in range(16)if T[i,k,j]]
      S.extend(i*48+k*16+j for j in range(16)if k==2 or j!=J0[0])
    N,r=R(J[S].T).nullspace()
    cols=np.array(N.entries(),np.int64).reshape(len(S),len(S))[:,:r].T
    V=np.zeros((r,2304),np.int64);V[:,S]=cols
    # Common slot-scale gauge is identical across all packet supports.
    if a<4:arrows.extend(V)
    f=dict(slots=I,differential_dimension=r,tangents=[[(int(i),int(v))for i,v in enumerate(row)if v]for row in V])
    print(a,I,r,flush=True)
    rec[str(a)]=f
 print('span packet tangent rank',R(np.stack(arrows)).rank())
 P0=Path('scout-D1017-DPS48-core-tetrad-tangents.json');P0.write_text(json.dumps(dict(prime=P,tetrads=TS,packets=rec,span_rank=R(np.stack(arrows)).rank()),indent=2)+'\n')
if __name__=='__main__':main()
