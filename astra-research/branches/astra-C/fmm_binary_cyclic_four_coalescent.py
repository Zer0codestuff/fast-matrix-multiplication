"""Exact finite consistency check for the four-polar-cube common-residue local models."""
import argparse,json
from collections import Counter
from itertools import product,permutations
from functools import reduce
from operator import xor
from pathlib import Path
from fmm_dyadic_four_local_cube_algebras import algebra
from fmm_binary_cyclic_diagonal_template import bits,rankrows,diag_pack
from fmm_binary_cyclic_residual_cubes import transpose,pack,cyc

def BIL(f,z):return (f&transpose(z)).bit_count()%2
def linear(x):return (x&273).bit_count()%2
def combine(v,x):return reduce(xor,(v[j] for j in bits(x)),0)
def span(L):return [combine(L,i) for i in range(1<<len(L))]
def basis(L):
    D=[]
    for z in L:
        if z not in span(D):D.append(z)
    return D

def tr(M,n):
    return [sum(((M[i]>>j)&1)<<i for i in range(n)) for j in range(n)]
def signature(M,n):
    T=tr(M,n)
    return rankrows(M),rankrows(x^y for x,y in zip(M,T)),rankrows(M+T),int(any(x>>i&1 for i,x in enumerate(M)))

def rowpack(v):
    return sum(x<<(9*i) for i,x in enumerate(v))
def bilpack(M,A):
    vals=[0]*9
    for i,m in enumerate(M):
        z=combine(A,m)
        for k in bits(A[i]):vals[k]^=z
    return rowpack(vals)

def matmul(F,G):
    return [combine(G,v) for v in F]

def tensor_push(S,A):
    n=len(A);z=0
    for i in bits(S):
        p,q=divmod(i,n*n);w,v=divmod(q,n)
        z^=pack(A[p],A[w],A[v])
    return z

def central(B,G):
    return matmul(matmul(B,G),B)==B

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    models=json.loads(Path('C-FMM-112-four-polar-cube-local-models.json').read_text())
    target=sum(1<<(81*(3*i+j)+9*(3*j+k)+(3*k+i)) for i,j,k in product(range(3),repeat=3))
    mask=(1<<81)-1
    data=json.loads(Path('C-FMM-113-F2-possible-diagonal-rank2-profiles.json').read_text())
    groups={};Cc=Counter();seen=set()
    for r in models:
        m=algebra(r['n'],r['kind'],r['mulcode']);ell=r['ell'];f=r['lambda_mask'];X=r['basis'];n=len(X)
        U={v:i for i,v in enumerate(span(X))}
        ell0=U[ell]
        M=[sum(((m(m(x,x)^m(x,ell),y)&f).bit_count()%2)<<j for j,y in enumerate(X)) for x in X]
        B=[sum(((m(m(x,ell),y)&f).bit_count()%2)<<j for j,y in enumerate(X)) for x in X]
        sig=signature(M,n)
        L=basis(M+tr(M,n));d=len(L);assert d==n-1
        L1=basis(L+[1<<i for i in range(n)]);assert L1[:d]==L
        H=span(L1)
        pre=[H.index(1<<i) for i in range(n)]
        tra=[(u&ell0).bit_count()%2 for u in L1]
        k=(sig,tuple(M),tuple(B),r['tensor'],tuple(pre),tuple(tra))
        if k in seen:continue
        seen.add(k);groups.setdefault(sig,[]).append((M,B,r['tensor'],pre,tra,r))
    output=[]
    for ix,q in enumerate(data):
        sig=tuple(q['signature'])
        G=groups.get(sig,[])
        if not G:continue
        Cc['matching_diagonal_profiles']+=1
        F=q['F'];Z=[(F>>(9*i))&511 for i in range(9)]
        D=span(basis(Z+tr(Z,9)));d=sig[2]
        assert len(D)==1<<d
        P0=[(span(v),v) for v in permutations(D[1:],d) if rankrows(v)==d]
        orientation_targets=[]
        for ss in product((False,True),repeat=4):
            R0=[(x,z,y) if s else (x,y,z) for (x,y,z),s in zip(q['bases'],ss)]
            orientation_targets.append((ss,target^reduce(xor,(cyc(*u) for u in R0),0)))
        cores={}
        for M,B,T,pre,tra,r in G:
            for H,v in P0:
                if [linear(x) for x in v]!=tra[:d]:continue
                A0=[H[j%(1<<d)] for j in pre]
                if bilpack(M,A0)!=F:continue
                Cc['valid_support_embeddings']+=1
                for w in range(1,512):
                    if linear(w)!=tra[-1] or w in H:continue
                    A=[x^(w if pre[j]>>d else 0) for j,x in enumerate(A0)]
                    Gram=[sum(BIL(u,v)<<i for i,v in enumerate(A)) for u in A]
                    Cc['central_trials']+=1
                    if not central(B,Gram):continue
                    Cc['central_rank6_matches']+=1
                    S=tensor_push(T,A)
                    if S not in cores:cores[S]=(r,A)
        Cc['distinct_pushes']+=len(cores)
        for S,(r,A) in cores.items():
            for o0,V in orientation_targets:
                Cc['oriented_flatten_tests']+=1
                X=S^V
                k=rankrows((X>>(81*i))&mask for i in range(9))
                if k<=6:
                    Cc['rank_at_most6']+=1
                    output.append(dict(diagonal_profile=ix,bases=q['bases'],orientation=o0,model=r,map=A,
                                       residual_tensor=hex(X),flatten_rank=k))
    Y=dict(counts=Cc,residuals=output)
    Path(a.out).write_text(json.dumps(Y,indent=2));print(dict(Cc))
