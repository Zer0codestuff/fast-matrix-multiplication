from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb
from random import Random
import json

D=4
def subt(x,y):return tuple(a-b for a,b in zip(x,y))
def scaled(s,x):return tuple(s*a for a in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mul(A,B):return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
def tr(A):return A[0]+A[3]
def trans(A):return (A[0],A[2],A[1],A[3])
def mu(A,B,C):return tr(mul(mul(A,B),C))
def nt(A):return scaled(1/next(a for a in A if a),A)
def coords(basis,v):
    aug=[list(r)+[Q(x)] for r,x in zip(zip(*basis),v)]
    for j in range(len(basis)):
        try: q=next(i for i in range(j,len(basis)) if aug[i][j])
        except StopIteration:return None
        aug[j],aug[q]=aug[q],aug[j]
        a=aug[j][j]
        aug[j]=[x/a for x in aug[j]]
        for k,r in enumerate(aug):
            if k!=j:aug[k]=subt(r,scaled(r[j],aug[j]))
    return tuple(r[-1] for r in aug)
def match(frame, dst, A, B):
    u=coords(frame[:-1],frame[-1]); v=coords(dst[:-1],dst[-1])
    ratios=tuple(b/a for a,b in zip(u,v))
    w=coords(frame[:-1],A)
    z=coords(dst[:-1],B)
    return nt(tuple(a*b for a,b in zip(ratios,w)))==nt(z)
def actual(L,t,stencil,X):
    w=(-1)**(t+1)*comb(L,t)
    V=[tuple(t*(p+1+(stencil+t)*xi) for p,xi in zip(y,(-2,-1,1,2))) for y in X]
    V[0]=scaled(w,V[0])
    return tuple(V)

def main():
    s=1;K=2;L=3*K+1;M=D+2+2*s
    rng=Random(732)
    X=[[tuple(Q(rng.randrange(-2007,2008)) for _ in range(D)) for _ in range(3)] for i in range(M)]
    rows=[]
    for i,free in enumerate(X):
        st=[actual(L,t,100*(i+1),free) for t in range(1,L+1)]
        for a,b,c in product(range(D),repeat=3):
            assert sum(A[a]*B[b]*C[c] for A,B,C in st)==0
        rows+=st
    fps=[mu(*r) for r in rows]
    assert len(set(fps))==len(fps) and not set(fps)&{0,1,-1,8}
    I=(Q(1),Q(0),Q(0),Q(1))
    u=(Q(1),Q(2),Q(0),Q(1))
    v=(Q(1),Q(-2),Q(0),Q(1))
    assert mul(u,v)==I
    pair_tests=0
    for A,B,C in rows:
        k=mu(A,B,C)
        assert k==mu(mul(A,u),mul(v,B),C)==mu(C,A,B)==mu(trans(B),trans(A),trans(C))
    for k in range(3):
        for a,b in combinations(rows,2):
            assert nt(a[k])!=nt(b[k])
            pair_tests+=1
    rays=[[rows[L*i][k] for i in range(M)] for k in range(3)]
    frames=0;mismatches=0
    for a in rays:
        for idx in combinations(range(M),D+1):
            t=[a[i] for i in idx]
            assert all(coords(t[:-1],t[-1]))
            frames+=1
    for a,b in permutations(rays,2):
        for idx in combinations(range(M),D+2):
            w=[a[i] for i in idx]; y=[b[i] for i in idx]
            assert not match(w[:-1],y[:-1],w[-1],y[-1])
            mismatches+=1
    print(json.dumps(dict(K=K,slack=s,stencils=M,nodes=len(rows),full_null_checks=M*D**3,
        distinct_fingerprints=len(set(fps)),tracked_pair_ray_checks=pair_tests,
        projective_frames=frames,failed_cross_leg_projectivities=mismatches,
        caveat="2x2 empty arithmetic core toy model; rigidity induction and characteristic-zero proof not delegated to fixture"),indent=2,sort_keys=True))
if __name__=='__main__':main()
