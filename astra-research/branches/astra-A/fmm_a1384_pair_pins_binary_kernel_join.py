"""Finite constructive pilot: joint flattening kernels after reserving 5/6 spectral edges."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1241_u5_one_external_direction import bitrank
from fmm_a1353_large_core_binary_small_mode_flags import rref_subspaces
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul

def row_pivots(X,h):
    b,c=(h+1)%3,(h+2)%3
    F=co.defaultdict(int)
    for i in X:F[i[b],i[c]]^=1<<i[h]
    # smallest-coordinate pivots as selectable physical rows
    P={}
    for v in F.values():
        while v:
            k=(v&-v).bit_length()-1
            if k not in P:P[k]=v;break
            v^=P[k]
    return sorted(P)
def jordan(X,rank):
    K=[row_pivots(X,h)for h in range(3)];D=list(map(len,K))
    if any(v>rank for v in D):return 'flat-too-large'
    if any(v!=rank for v in D):return 'undersaturated'
    I=[{i:j for j,i in enumerate(a)}for a in K];T={tuple(d[i]for d,i in zip(I,t))for t in X if all(i in d for d,i in zip(I,t))}
    M=[[0]*rank for _ in range(rank)]
    for i,j,k in T:M[i][j]^=1<<k
    def invert(U):
        V=[x|(1<<(rank+i))for i,x in enumerate(U)]
        for i in range(rank):
            r=next((r for r in range(i,rank)if V[r]>>i&1),None)
            if r is None:return
            V[i],V[r]=V[r],V[i]
            for j in range(rank):
                if i!=j and V[j]>>i&1:V[j]^=V[i]
        return [v>>rank for v in V]
    def mv(A,x):
        r=0
        for i in range(rank):
            if x>>i&1:r^=A[i]
        return r
    def mm(A,B):return [mv(B,x)for x in A]
    N=[0]*rank;last=0;z=None
    for i in range(1,1<<rank):
        x=i^(i>>1);j=(x^last).bit_length()-1
        N=[u^v for u,v in zip(N,M[j])]
        F=invert(N)
        if F is not None:z=F;break
        last=x
    if z is None:return 'no-invertible'
    L=[mm(A,z)for A in M]
    if any(mm(A,A)!=A for A in L):return 'not-idempotent'
    if any(mm(A,B)!=mm(B,A)for A,B in it.combinations(L,2)):return 'noncommute'
    return 'exact-binary-can-diagonalize'

def equations(D,E,h,lam,n):
 b,c=(h+1)%3,(h+2)%3;B=co.defaultdict(int)
 for j,X in enumerate([*E,D]):
    for t in X:
        if lam>>t[h]&1:B[t[b],t[c]]^=1<<j
 return [v for v in B.values()if v]
def solve(R,n):
 P={}
 for v in R:
    while v:
        k=(v&-v).bit_length()-1
        if k not in P:P[k]=v;break
        v^=P[k]
 if n in P:return None
 B=[]
 for a in [-1,*(i for i in range(n)if i not in P)]:
    w=1<<(n if a<0 else a)
    for i in sorted(P,reverse=True):
        if (P[i]&w).bit_count()%2:w|=1<<i
    B.append(w&((1<<n)-1))
 return B
def decode(X0,U,x):
 Y=set(X0)
 for j,V in enumerate(U):
    if x>>j&1:Y^=V
 return Y
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0]
 T={tuple(i)for i,z in H['residual']if Q(z).numerator%2};R=tables()
 I=[];E=[]
 for h in range(3):
    for i,(u,g,v)in enumerate(R[h]):
        j=[k for k,t in enumerate(R[g])if t[0]==v]
        if h<g:
            I.append(((h,i),(g,j[0])))
            E.append((h,{k for k,z in enumerate(u)if Q(z).numerator%2},g,{k for k,z in enumerate(v)if Q(z).numerator%2}))
 D=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())['classes']
 rr=random.Random(1384);t0=time.monotonic();R0=[]
 for O in D:
    absent=O['absent'];U=[];A=[i for i in range(6)if i!=absent];need=len(A)-4;rank=13-len(A)
    for i in A:
        a,u,b,v=E[i];c=3-a-b
        for k in range(9):U.append({tuple({a:r,b:s,c:k}[h]for h in range(3))for r,s in it.product(u,v)})
    L=[]
    for h,V in enumerate(O['spaces']):
        W=[sum((Q(z).numerator%2)<<i for i,z in enumerate(v))for v in V['space']]
        assert len(bitrank(W))==len(W)
        L.append([[__import__('functools').reduce(int.__xor__,(W[i]for i in range(len(W))if k>>i&1),0)for k in J]
                    for J in rref_subspaces(len(W),need)])
    eq={}
    for h,V in enumerate(L):
        for J in V:
            for a in J:
                eq[h,a]=equations(T,U,h,a,len(U))
    C=co.Counter();witness=[];possible=[]
    for W in it.product(*L):
        if time.monotonic()-t0>110:break
        flag=[(h,i)for h,A0 in enumerate(W)for i in A0]
        V=solve([z for k in flag for z in eq[k]],len(U))
        if V is None:
            C['kernels-inconsistent']+=1;continue
        C['kernels-compatible']+=1;n=len(V)-1;C['linear_free_'+str(n)]+=1
        possible.append(dict(kernels=W,free=n))
        tests=min(1<<n,1024)
        ids=range(tests)if tests==(1<<n)else [0,*[rr.randrange(1<<n)for _ in range(tests-1)]]
        for z in ids:
            x=V[0]
            for i,v in enumerate(V[1:]):
                if z>>i&1:x^=v
            Y=decode(T,U,x)
            result=jordan(Y,rank);C[result]+=1
            if result.startswith('exact'):
                witness.append(dict(kernels=W,unknown_mask=x,residual=sorted(Y)))
                break
        if witness:break
    print(absent,dict(C),'binary witness',bool(witness),flush=True)
    R0.append(dict(absent=absent,counts=C,witness=witness,linear_kernels=possible))
    if witness:break
 with Path('FMM-A1384-pair-pins-binary-kernel-join-result.json').open('x')as file:json.dump(R0,file)
if __name__=='__main__':main()
