from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json
def base(q):
    eta=F(3,4*q)
    pts=[[F(0)]*q]+[[F(i==j) for j in range(q)]for i in range(q)]+[[eta]*q]
    pts=[[x+sum(p)/q for x in p]for p in pts]
    return pts,[-a/eta for a in [-F(1,4)]+[-eta]*q+[F(1)]]
def make(q,m):
    D=q+2;pts,w=base(q)
    # Alternating 0/1 on an even prefix; use * at the end if odd,
    # so the cyclic first/last positions also differ.
    anchors=[i%2 for i in range(m)]
    if m%2:anchors[-1]=D-1
    assert all(anchors[i]!=anchors[(i+1)%m] for i in range(m))
    L=[[[F(1)]+[a-b for a,b in zip(p,pts[anchors[(i+1)%m]])]+[1/w[s] if s==anchors[i] else F(0)]
        for s,p in enumerate(pts)]for i in range(m)]
    return w,L
def st(q,i):return 0 if i==0 else 2 if i==q+1 else 1
def target(q,S):
    J=[i for i in S if i]
    return int(J==[q+1] or len(J)==2 and J[0]==J[1]<=q)
def mul(it):
    c=F(1)
    for x in it:
        if not x:return F(0)
        c*=x
    return c
def coefficient(w,L,S):
    return sum(a*mul(L[j][i][u] for j,u in enumerate(S))for i,a in enumerate(w))

coeffs=0;motifs=0
for q in range(1,6):
    for m in range(3,8):
        if (q+2)**m>135000:continue
        w,L=make(q,m)
        for S in product(range(q+2),repeat=m):
            deg=sum(st(q,i)for i in S)
            if deg<=2 or deg>m:
                assert coefficient(w,L,S)==(target(q,S) if deg==2 else 0)
                coeffs+=1
        motifs+=1

shells=0
for q,m,n,b in ((2,4,2,(1,1,1,1)),(2,3,3,(2,2,2)),(3,5,2,(1,1,1,1,0)),(2,4,3,(2,2,1,1))):
    w,L=make(q,m);assert sum(b)==2*n
    alphabets=[[J for J in product(range(q+2),repeat=n) if sum(st(q,j)for j in J)==a]for a in b]
    for J in product(*alphabets):
        columns=list(zip(*J))
        got=mul(coefficient(w,L,S)for S in columns)
        expected=mul(target(q,S)for S in columns)
        assert got==expected
        shells+=1

c3=[[[1,(a+i)%3,int((a+i)%3==1)*2]for a in range(3)]for i in range(3)]
for I in product(range(3),repeat=3):
    deg=sum(I)
    val=sum(2*mul(c3[i][a][I[i]]for i in range(3))for a in range(3))%3
    if deg!=3: assert val==(target(1,I) if deg==2 else 0)
    assert val==sum(2*mul(c3[i][a][I[(i+1)%3]]for i in range(3))for a in range(3))%3
a1=sum(2*mul(c3[i][a][[0,1,2][i]]for i in range(3))for a in range(3))%3
a2=sum(2*mul(c3[i][a][[0,2,1][i]]for i in range(3))for a in range(3))%3
assert a1!=a2
r=dict(status='PASS',base_tapes=motifs,low_and_high_weight_coefficients=coeffs,exact_weight_shell_coefficients=shells,c3_counterexample_coeffs=27)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
