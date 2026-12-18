#!/usr/bin/env python3
"""Limited transport attempt assuming the projected C factors span the full output mode. Not an inequivalence test."""
from pathlib import Path
import json,itertools
D=Path(__file__).resolve().parent
import sys
sys.path.insert(0,str(D.parent))
from lift_core import *
from find_rank3_completion import system,solve
def mask(v):return sum((a&1)<<j for j,a in enumerate(v))
def collect(nm):
    X=json.loads((D/(nm+'_residual_8cube.json')).read_text())
    Y=json.loads((D/(nm+'_core_boundary.json')).read_text())
    return [int(v)&1 for v in X['residual']], [tuple(mask(f) for f in t) for t in Y['core_terms']]
def maps_over(A,B,d):
    L=system(A)
    if len(L)!=d:return None
    cols=[xor_words(B[i] for i in bits(solve(L,1<<j))) for j in range(d)]
    if not all(xor_words(cols[i] for i in bits(a))==b for a,b in zip(A,B)):return None
    if len(system(cols))!=d:return None
    return cols
def change(A,U,m):
    out=[0]*512
    for i,j,k in itertools.product(range(8),repeat=3):
        q=64*i+8*j+k
        if not A[q]:continue
        L=[i,j,k]
        for x in bits(U[L[m]]):
            M=L.copy();M[m]=x;t=64*M[0]+8*M[1]+M[2];out[t]^=1
    return out
def row_sense(T,b,m):
    # Role m is top variable; other role projected lower 6 and all C.
    return sum(T[64*(b if m==0 else i+2)+8*(b if m==1 else i+2)+j]<<(i*8+j) for i in range(6) for j in range(8))
def incidence(X):
    n=len(X);N=1<<n
    single=[[0]*(3*(n+1)) for _ in X]
    edge=[[[0]*(3*(n+1)) for _ in X] for _ in X]
    for m in range(3):
        q=[0]*N
        for b in range(1,N):
            l=b&-b;q[b]=q[b^l]^X[l.bit_length()-1][m]
            if q[b]:continue
            w=m*(n+1)+b.bit_count();members=list(bits(b))
            for i in members:single[i][w]+=1
            for i,j in itertools.combinations(members,2):
                edge[i][j][w]+=1;edge[j][i][w]+=1
    return single,edge
def match(A,B):
    a0,a1=incidence(A);b0,b1=incidence(B);n=len(A)
    p=[None]*n;unused=set(range(n))
    choose=[{j for j in range(n) if a0[i]==b0[j]} for i in range(n)]
    def walk():
        if not unused:yield tuple(p);return
        options=[]
        for i in range(n):
            if p[i] is not None:continue
            M=[j for j in sorted(unused&choose[i]) if all(a1[i][k]==b1[j][p[k]] for k in range(n) if p[k] is not None)]
            options.append((len(M),i,M))
        _,i,M=min(options)
        for j in M:
            p[i]=j;unused.remove(j)
            yield from walk()
            p[i]=None;unused.add(j)
    yield from walk()
def find(T,A,U,B):
    for p in match(A,B):
        Q=[maps_over([r[j] for r in A],[B[i][j] for i in p],6 if j<2 else 8) for j in range(3)]
        if any(v is None for v in Q):continue
        BB=change(T,Q[2],2)
        offsets=[[1,2]+[x*4 for x in Q[j]] for j in range(2)]
        BB=change(change(BB,offsets[0],0),offsets[1],1)
        maps=[]
        for m in range(2):
            RR=[row_sense(BB,j,m) for j in range(8)];Y=[row_sense(U,j,m) for j in range(2)]
            L=system(RR)
            v=[solve(L,y) for y in Y]
            if None in v:break
            assert len(L)==8
            X=[sum(((r>>j)&1)<<i for i,r in enumerate(v))|((1<<j) if j>=2 else 0) for j in range(8)]
            if len(system(X))!=8:break
            maps.append(X)
        if len(maps)!=2 or change(change(BB,maps[0],0),maps[1],1)!=U:continue
        final=[[(xor_words(maps[m][i] for i in bits(c))) for c in offsets[m]] for m in range(2)]+[Q[2]]
        assert change(change(change(T,final[0],0),final[1],1),final[2],2)==U
        yield p,final
def main():
    src='4x4x4_48_201';dst='4x4x4_48_canonical';T,A=collect(src);U,B=collect(dst)
    if min(len(system(t[2] for t in V)) for V in (A,B))<8:
        print('This limited method requires C to span dimension 8; the core spans only 6. No equivalence or inequivalence tested.')
        return
    S=list(find(T,A,U,B));print('transport equivalences found',len(S),flush=True)
    if S:
        p,final=S[0]
        (D/'201_canonical_residual_f2_equivalence.json').write_text(json.dumps({'201_to_canonical_binary_maps_column_masks':final,'indexed_core_pair_permutation':p,'exact_equations':512,'core_pairs_checked':len(A),'transports_found':len(S)},indent=2)+'\n')
        print(final,p,'verified 512 coefficients and all',len(A),'bottom pairs',flush=True)
    G=list(find(T,A,T,A));print('201 automorphisms preserving projected core pairs',len(G),flush=True)
    if G:
        (D/'201_residual_f2_core_automorphisms.json').write_text(json.dumps([{'permutation':p,'maps':w} for p,w in G],separators=(',',':'))+'\n')
if __name__=='__main__':main()
