"""Exact term liveness in all ordinary macro rectangles of a biflag masked seed."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from collections import defaultdict,Counter
from fractions import Fraction as F
import gzip,json,sys,time
from install_E51_column_aggregate import load,read,normalize
from E35_logical_potential_merge_search import compressed
from E35_odd_triangle_star_potential_materialize import verify
from regroup_E35_band_matched import leaves
L=leaves()

def scout(p,limit=9):
 J=json.loads(p.read_bytes());n=J['shape'][0];V,W=J['V'],J['W'];m,l=len(V),len(W)
 X=(tuple(range(m)),tuple(range(m,2*m)),tuple(range(2*m,2*m+2*l)),tuple(range(2*m+2*l,n)))
 C={i:k for k,U in enumerate(X)for i in U};M=tuple(set(V)for V in J['masks'])
 f=Path(J['physical']['archive'])
 with gzip.open(f,'rt')as z:S,r=load(z);T=tuple(read(a)for a in z)
 assert S==(n,n,n) and len(T)==r
 A=[[[0]*4 for _ in range(4)]for h in range(3)]
 for t,(w,V0)in enumerate(T):
    a=1<<t
    for U,F0 in zip(A,V0,strict=True):
        for i,j in {tuple(C[k]for k in divmod(h,n))for h,q in F0}:U[i][j]|=a
 @lru_cache(None)
 def K(h,I,J0):
    a=0
    for i,j in product(I,J0):a|=A[h][i][j]
    return a
 def allowed(h,I,J0):return all(i*n+j not in M[h]for U,V in product(I,J0)for i,j in product(X[U],X[V]))
 U=list(tuple(i for i in range(4)if j>>i&1)for j in range(1,16));Z=[]
 for V in product(U,repeat=3):
    if not all(allowed(h,V[h],V[(h+1)%3])for h in range(3)):continue
    D=tuple(tuple(i for j in v for i in X[j])for v in V);S0=tuple(map(len,D));a=K(0,V[0],V[1])&K(1,V[1],V[2])&K(2,V[2],V[0]);Q=L[tuple(sorted(S0))]
    Z.append((a.bit_count()-Q,a.bit_count(),Q,S0,V,D,a))
 Z.sort(key=lambda t:(t[0],-sum(t[3]),t[1],t[4]))
 U0=[];Q0=set();tested=0
 def pop(t):
    while t:
        j=(t&-t).bit_length()-1;t^=1<<j;yield j
 for gap,raw,q,S1,V,D,a in Z:
    K0=(tuple(sorted(S1)),gap)
    if K0 in Q0:continue
    Q0.add(K0)
    if tested>=limit or max(S1)<12:continue
    tested+=1
    maps=[{i:j for j,i in enumerate(Q)}for Q in D];P=[]
    for i in pop(a):
        w,U=T[i];G=[]
        for k,F0 in enumerate(U):
            t=(k+1)%3;A=maps[k];B=maps[t]
            Z0={A[i]*S1[t]+B[j]:c for h,c in F0 for i,j in (divmod(h,n),)if i in A and j in B}
            c,Y=normalize(Z0);assert c;w*=c;G.append(tuple(sorted(Y)))
        P.append((w,tuple(G)))
    V0,K=compressed(P)
    row=dict(shape=S1,macro_cat=V,ordinary=q,raw=raw,final=len(V0),compressions=K,gap=len(V0)-q)
    print(row,flush=True)
    if len(V0)<q:
        stem='x'.join(map(str,S1))+f'_m{len(V0)}_Q_B-E35-BIFLAG-SUBBOX-EXACT-'+p.stem.split('_Q_')[1].removesuffix('-certificate')
        row['physical']=verify(S1,V0,stem,[set(),set(),set()])
    U0.append(row)
 X=dict(source=p.name,tested_boxes=len(Z),full_replay_tests=tested,closest_raw=[dict(gap=g,raw=r,ordinary=q,shape=S0,macro_cat=V)for g,r,q,S0,V,D,a in Z[:30]],recompressed=U0,scope='all literal ordinary macro rectangles, broad pinned ordinary prices, exact projection survival; generic recompression only in the explicit shortlist')
 Path(p.name.removesuffix('-certificate.json')+'-subbox-scout.json').write_text(json.dumps(X,indent=2)+'\n')
if __name__=='__main__':scout(Path(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 9)
