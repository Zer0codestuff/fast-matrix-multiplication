#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction as Q
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F609_radix_lookahead_verify import ld,sq,classical,st4
P=Path(__file__).parent
H=json.loads((P/'F611_COMPLETE_SANDWICH_MARKER_ATLAS.json').read_text())
def bracket(f,lo,hi):
    lo,hi=Q(lo),Q(hi);assert f(lo)<0<f(hi)
    for _ in range(224):
        x=(lo+hi)/2
        if f(x)<0:lo=x
        else:hi=x
    return lo,hi
def accept(i,j,b,m,M,r,L):
    h=b**m
    for _ in range(m):
        h//=b
        if b*(i//h)+j//h==M:
            r+=1
            if r==L:return False
        else:r=0
        i%=h;j%=h
    return True
def ver(b,Lu,mark,full,small):
    def sparse(tt):return [tuple(tuple((i//b,i%b,int(v)) for i,v in enumerate(f) if v) for f in row) for row in tt]
    assert all(int(x)==x for tt in (full,small) for row in tt for f in row for x in f)
    Full,Small=map(sparse,(full,small))
    special=next(i for i,row in enumerate(Full) if all(len(f)==1 and f[0][:2]==(0,0) for f in row))
    cases=[]
    rng=Random(612+b+Lu)
    def rec(A,B,m,r):
        n=b**m;h=n//b
        AC=[[(0 if not accept(j,i,b,m,mark[2],r,Lu) else 1) for j in range(n)] for i in range(n)]
        if m==1:return [[AC[i][j]*sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        # algorithm index -> old physical index (add next digit to chosen top digit).
        mp=[((q//h+(q//(h//b))%b)%b)*h+q%h if r<Lu-1 else q for q in range(n)]
        inv=[0]*n
        for i,j in enumerate(mp):inv[j]=i
        X0=[[A[mp[i]][mp[j]] for j in range(n)] for i in range(n)]
        X1=[[B[mp[i]][mp[j]] for j in range(n)] for i in range(n)]
        C=[[0]*n for _ in range(n)]
        for t,(U,V,W) in enumerate(Full if r<Lu-1 else Small):
            X,Y=[[[sum(c*M[h*i+a][h*j+d] for i,j,c in F) for d in range(h)] for a in range(h)] for M,F in ((X0,U),(X1,V))]
            child=r+1 if (r<Lu-1 and t==special) else 0
            for z,(i,j) in product(range(2),product(range(h),repeat=2)):
                assert not (X,Y)[z][i][j] or accept(i,j,b,m-1,mark[z],child,Lu)
            Z=rec(X,Y,m-1,child)
            for j,i,c in W:
                for a,d in product(range(h),repeat=2):C[h*i+a][h*j+d]+=c*Z[a][d]
        return [[C[inv[i]][inv[j]]*AC[i][j] for j in range(n)] for i in range(n)]
    for m in range(1,4):
        n=b**m
        for r in range(Lu):
            A,B=[[[rng.randrange(-5,6) if accept(i,j,b,m,M,r,Lu) else 0 for j in range(n)] for i in range(n)] for M in mark[:2]]
            C=rec(A,B,m,r)
            assert all(C[i][j]==(sum(A[i][k]*B[k][j] for k in range(n)) if accept(j,i,b,m,mark[2],r,Lu) else 0) for i,j in product(range(n),repeat=2))
            cases.append([m,r,n*n])
    return cases
d={}
for b,full,M,small in [(3,ld,(0,6,8),classical(3,(0,6,8))),(4,sq,(0,12,15),st4)]:
    R=len(full);T=len(small)
    h=[tuple(v) for v in H[str(b)]['histogram']]
    classic=(b**3-3*b,b,b,0,b,0,0,0)
    target=sorted([classic]+[(R-sum(bits),bits[2],bits[1],0,bits[0],0,0,0) for bits in product(range(2),repeat=3)])
    assert sorted(h)==target
    records=[]
    for L in range(2,32):
        F=lambda x:x**(L+1)-R*x**L+(R-1-T)*x+T
        G=lambda x:x**(L+1)-R*x**L+2*x+R-3
        a,A=bracket(F,R-1,R);bb,B=bracket(G,R-1,R)
        assert A<bb
        records.append([L,*[str(x) for x in (a,A,bb,B)]])
    OO=[ver(b,L,M,full,small) for L in (2,3,4)]
    d[b]=dict(root_brackets=records,full_signed_physical_cases=OO,outputs=sum(c[-1] for l in OO for c in l),R=R,T=T)
(P/'F612_RADIX_RUN_MASKS_EXACT.json').write_text(json.dumps(d,indent=1)+'\n')
print({b:(d[b]['R'],d[b]['T'],d[b]['outputs'],len(d[b]['root_brackets'])) for b in d})
