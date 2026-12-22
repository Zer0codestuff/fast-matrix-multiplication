"""Pure F2 verification of B trace lane descended tape and internal helpers."""
from random import Random
from itertools import product
from pathlib import Path
src=Path(__file__).with_name("fmm_C898_polynomial_private_exact.py")
exec(src.read_text().split("\nrun(4,1,7)")[0])
IRRED[9]=(1<<9)|(1<<4)|1

def bits(x):
    while x:
        l=x&-x;yield l.bit_length()-1;x^=l

def pivot_with(A,ids):
    R={};J=[]
    for i in ids:
        x=A[i];y=1<<i
        while x:
            t=x.bit_length()-1
            if t not in R:
                R[t]=(x,y);J.append(i);break
            a,b=R[t];x^=a;y^=b
    return R,J

def solve(R,x):
    y=0
    while x:
        a,b=R[x.bit_length()-1];x^=a;y^=b
    return y

def audit(L,a,w):
    q=1<<L;s=(1<<a)-1
    M,I,P=field(L)
    tr=[]
    for u in range(q):
        v=u;z=0
        for j in range(L):z^=v;v=M[v][v]
        assert z in (0,1);tr.append(z)
    reps=[];seen=set()
    for r in range(0,q-1,s):
        if r not in seen:
            reps.append(r);seen.update(r*(1<<j)%(q-1) for j in range(L))
    reps=reps[:w];assert len(reps)==w
    F=[[tr[P[u][p]] if u else 0 for u in range(q)] for p in reps]
    G=[[tr[P[u][(-r)%(q-1)]] if u else 0 for u in range(q)] for r in reps]
    gp={(p,r):sum((F[p][u]&G[r][u])<<u for u in range(q))
       for p,r in product(range(w),repeat=2)}
    not0=(1<<q)-2
    checks=0
    # Verbatim trace expansion tested with independently accumulated orbit parities.
    for p,r in product(range(w),repeat=2):
        J=set()
        for h,j in product(range(L),repeat=2):
            x=(reps[p]*(1<<h)-reps[r]*(1<<j))%(q-1)
            J.symmetric_difference_update({x})
        assert (0 in J)==(p==r)
        assert all(i%s==0 for i in J)
        for u in range(1,q):
            x=0
            for j in J:x^=P[u][j]
            assert x==(F[p][u]&G[r][u]);checks+=1
    # The binary code is generated directly by translated residual functions, plus 1.
    U=[(1<<q)-1]
    trans={}
    for p,r in product(range(w),repeat=2):
        S=list(bits(gp[p,r]^(not0 if p==r else 0)))
        T=list(bits(gp[p,r]))
        for y in range(q):
            U.append(sum(1<<(u^y) for u in S))
            trans[p,r,y]=sum(1<<(u^y) for u in T)
    R,J=pivot_with(U,range(len(U)));base=[b[0] for b in R.values()];D=len(base)
    ev=[sum(((x>>u)&1)<<i for i,x in enumerate(base)) for u in range(q)]
    rng=Random(L+w)
    for it in range(1000):
        nums=list(range(q));rng.shuffle(nums)
        R0,H0=pivot_with(ev,nums)
        K0=set(H0);R1,H1=pivot_with(ev,[i for i in nums if i not in K0])
        if len(H0)==len(H1)==D:break
    else: raise RuntimeError("no packed bases in this finite fixture")
    assert set(H0).isdisjoint(H1) and 2*D<=q
    stages=0
    for R,T in [(R0,[i for i in range(q) if i not in set(H0)]),(R1,H0)]:
        W={i:solve(R,ev[i])^(1<<i) for i in T}
        for v in T:
            for p,r in product(range(w),repeat=2):
                z=trans[p,r,v]
                for i in T:
                    assert (z&W[i]).bit_count()%2==int(v==i and p==r)
                    stages+=1
    print(f"q={q}, w={w}, lane reps={reps}, binary helper dimension {D}: "
          f"{checks} exact field-to-bit expansion checks and {stages} exact decoded diagonal entries across both tapes")

audit(9,3,9)
