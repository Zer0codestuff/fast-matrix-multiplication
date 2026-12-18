"""Independent verification on raw coordinates, without the A189 matrix routine."""
import argparse,json,math,hashlib
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path

def incl(B,x):
    z=x
    while z:
        i=(z&-z).bit_length()-1
        if i not in B:B[i]=z;return 1
        z^=B[i]
    return 0

def normal(B,x):
    for i,w in sorted(B.items()):
        if x>>i&1:x^=w
    return x

def pivots(S):
    H={};J=[];n=len(S);m=len(S[0]);
    for j in range(m):
        u=sum((int(S[k][j])&1)<<k for k in range(n))
        if incl(H,u):J.append(j)
    return J

def vbits(x,P=None):
    if P is None:P=range(len(x))
    return sum((int(x[i])&1)<<j for j,i in enumerate(P))

def check(A):
    S=[pivots([a[j] for a in A]) for j in range(3)];D=list(map(len,S));assert D==[8,8,11]
    C=[0]*D[2]
    for a in A:
         xyz=[[i for i,j in enumerate(P) if int(a[k][j])&1] for k,P in enumerate(S)]
         for i,j,k in product(*xyz):C[k]^=1<<(i*D[1]+j)
    E={}
    for w in C:incl(E,w)
    assert len(E)==11
    H=defaultdict(list);K={};outer=[0]*256
    for u in range(1,256):
        w=u&-u;i=w.bit_length()-1;outer[u]=outer[u^w]|(1<<(8*i))
    for u,v in product(range(1,256),repeat=2):
        x=outer[u]*v;q=normal(E,x);H[q].append(x)
        if not q:incl(K,x)
    assert len(H[0])==25 and len(K)==9
    # Take the image modulo the fixed 9D space first; count distinct coset images.
    I=Counter();J=Counter()
    for q,R in H.items():
        if not q:continue
        L=set(normal(K,x) for x in R);assert all(L)
        I[len(L)]+=1
        F={}
        for x in L:incl(F,x)
        J[len(F)+len(K)]+=1
    assert I=={1:61271,2:24} and J=={10:61271,11:24}
    return S,C,I,J

def main():
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('a189',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    Z0=a.native.read_bytes();Z=json.loads(Z0);Y=json.loads(a.a189.read_bytes());T=list(zip(Z['u'],Z['v'],Z['w']));A=[T[i] for i in Y['native_anchors']]
    S,C,I,J=check(A);H=[{} for _ in range(3)]
    for u in A:
        for k,x in enumerate(u):incl(H[k],vbits(x))
    result=[]
    for i,u in enumerate(T):
        if i in Y['native_anchors']:continue
        out=[k for k,v in enumerate(u) if normal(H[k],vbits(v))]
        if len(out)>1:result.append(dict(index=i,out=out,covered_by_two_mode_projection=True));continue
        V=[*A,u];P=[pivots([a[k] for a in V]) for k in range(3)];D=list(map(len,P));R=[]
        for k in range(3):
            x=(k+1)%3;y=(k+2)%3;S0=[0]*D[k]
            for a0 in V:
                xyz=[[i for i,j in enumerate(q) if int(a0[h][j])&1] for h,q in enumerate(P)]
                for a1,b,c in product(xyz[k],xyz[x],xyz[y]):S0[a1]^=1<<(b*D[y]+c)
            B={}
            for z in S0:incl(B,z)
            R.append(len(B))
        result.append(dict(index=i,out=out,covered_by_two_mode_projection=False,compact_dims=D,flattening_ranks=R,
               cheapest_rank_one_space=min([((1<<D[(k+1)%3])-1)*((1<<D[(k+2)%3])-1) for k in range(3) if R[k]>=12],default=None)))
    with a.out.open('x') as q:json.dump(dict(native_sha256=hashlib.sha256(Z0).hexdigest(),native_anchors=Y['native_anchors'],
        original_coordinate_projections=S,contraction_slices=list(map(hex,C)),mod_fixed_rank_one_subspace_distinct_reps=I,
        independent_extension_histogram=J,exact_unrestricted_rank=13,helper_outside_histogram=Counter(len(s['out']) for s in result),
        rank13_helper_candidates=[s for s in result if not s['covered_by_two_mode_projection']],all_helpers=result),q,indent=2);q.write('\n')
    print(dict(verified=J,helpers=Counter(len(s['out']) for s in result),special=[s for s in result if not s['covered_by_two_mode_projection']]),flush=True)
if __name__=='__main__':main()
