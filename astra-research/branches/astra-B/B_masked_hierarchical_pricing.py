"""Small exact pricing grammar for projected matrix tensors and recursive outer clipping."""
from pathlib import Path
from itertools import product,permutations
from functools import lru_cache
import sys,json,time
from regroup_E35_band_matched import leaves,HERE
from scout_E51_two_cohort_outer_frontier import r51
from scout_E35_one_defect_outer_frontier import r1,e35_two,weak,support,RULES,winograd_certificate

def from_holes(K,holes):
    V=[]
    for k,H in enumerate(holes):
        n=K[(k+1)%3];W=[0]*K[k]
        for x in H:W[x//n]|=1<<(x%n)
        V.append(tuple(W))
    return tuple(V)

def all_live_count(K,M):
    a,b,c=K;tot=0;allc=(1<<c)-1;allb=(1<<b)-1
    C=[allc^sum(((M[2][k]>>i)&1)<<k for k in range(c))for i in range(a)]
    for i,Y in enumerate(M[0]):
        use=allb^Y
        while use:
            j=use&-use;k=j.bit_length()-1;use-=j
            tot+=((allc^M[1][k])&C[i]).bit_count()
    return tot

def saturated(K,M):
    """Retain exactly those factor coordinates occurring in a surviving triangle."""
    V=[];Pr=[]
    for k,W in enumerate(M):
        n=K[(k+1)%3];cap=(1<<n)-1;R=tuple(cap^m for m in W);V.append(R)
        Pr.append(tuple(sum(((x>>j)&1)<<i for i,x in enumerate(R))for j in range(n)))
    out=[]
    for k,R in enumerate(V):
        b=(k+1)%3;c=(k+2)%3;n=K[b];cap=(1<<n)-1;mask=[]
        for i,S in enumerate(R):
            keep=0
            while S:
                e=S&-S;j=e.bit_length()-1;S-=e
                if V[b][j]&Pr[c][i]:keep|=e
            mask.append(cap^keep)
        out.append(tuple(mask))
    return tuple(out)

def reduce(K,M):
    good=[list(range(k))for k in K]
    while True:
        keep=[]
        for k in range(3):
            p=(k+2)%3;q=(k+1)%3
            mp=sum(1<<j for j in good[k]);mq=sum(1<<j for j in good[q]);V=[]
            col=mp
            for i in good[p]:col&=M[p][i]
            for i in good[k]:
                if (col>>i)&1:continue
                if M[k][i]&mq==mq:continue
                V.append(i)
            keep.append(V)
        if keep==good:break
        good=keep
    if not all(good):return (0,0,0),((),(),())
    if list(map(len,good))==list(K):return K,M
    H=tuple(len(W)for W in good);V=[]
    for k in range(3):
        q=(k+1)%3
        V.append(tuple(sum(((M[k][i]>>j)&1)<<e for e,j in enumerate(good[q]))for i in good[k]))
    return H,tuple(V)

def leaf_cost(K,M,L,strong=True):
    K,M=reduce(K,saturated(K,M))
    if not all(K):return 0,'complete zero factor'
    X=tuple(sorted(K));r=L[X];cmd='whole leaf'
    # All term products used by the masked classical contraction.
    v=all_live_count(K,M)
    if v<r:r=v;cmd='masked classical'
    def gap(k,j,row):
        if j==(k+1)%3:bits=M[k][row]
        else:
            assert k==(j+1)%3
            bits=sum(((M[j][i]>>row)&1)<<i for i in range(K[j]))
        return K[j]-(((1<<K[j])-1)^bits).bit_length()
    if X[-1]%2 and X[0]>=8 and X[0]==X[1]==X[2]-1:
        d=X[-1]//2;k=K.index(X[-1]);u,v=(k+1)%3,(k+2)%3
        for a,b in [(u,v),(v,u)]:
            w0,w1=gap(k,a,K[k]-1),gap(k,b,K[k]-1)
            z=e35_two(2*d+1)-(d*w0 if strong else weak(d,w0))-weak(d,w1)
            if z<r:r=z;cmd=('two-defect',tuple(K),(w0,w1))
    elif X[-1]%2 and X[0]>=8 and X[1]==X[2] and X[0]<=X[1]-1:
        d=X[-1]//2;k=2*d-X[0];s=K.index(X[0]);i,j=(s+1)%3,(s+2)%3
        if not (k==0 or 1<=k<=d-4):return r,cmd
        for a,b in [(i,j),(j,i)]:
            wb,wc=gap(a,b,K[a]-1),gap(b,s,K[b]-1)
            if k==0:
                z=r1(d)-d*(wb+wc)-d*int(wc==2*d)
                if strong:
                    wa=gap(a,s,K[a]-1);z0=min(z-weak(d,wa),z)
                    for h in range(1,d+1):
                        ww=gap(a,b,K[a]-1-h)
                        if not ww:break
                        t=min(ww,d-1);z0=min(z0,z-h*t-h*min(h,t)-t*int(h==d))
                    z=z0
            else:
                z=r51(d,k)-(d-k)*wb-d*wc-min(k-1,wc)-(d-1)*int(wc==X[0])
            if z<r:r=z;cmd=('one-defect',tuple(K),(wb,wc))
    return r,cmd

def mapped_masks(M,T,U):
    A=[(0,v[0])for v in U]
    H=tuple(min(max(U[i][a]for a,b in T[i]),max(U[i][b]for a,b in T[(i+2)%3]))for i in range(3))
    V=[]
    for k in range(3):
        j=(k+1)%3;n=H[j];mask=(1<<n)-1;R=[]
        for h in range(H[k]):
            v=mask
            for p,q in T[k]:
                if h>=U[k][p]:continue
                allowed=min(n,U[j][q]);a=(1<<allowed)-1
                L=M[k][A[k][p]+h]>>A[j][q]
                v &= (L&a)|(mask^a)
            R.append(v)
        V.append(tuple(R))
    return H,tuple(V)
def subshape(K,M,axis,U):
    H=list(K);H[axis]=len(U);V=list(M);V[axis]=tuple(M[axis][i]for i in U)
    j=(axis+2)%3
    V[j]=tuple(sum(((q>>v)&1)<<i for i,v in enumerate(U))for q in M[j])
    return tuple(H),tuple(V)

def split_tree(K,M,L,depth=2):
    @lru_cache(maxsize=24000)
    def cost(Q,V,d):
        r,p=leaf_cost(Q,V,L)
        if not d or r==0:return r,p
        for a,k in enumerate(Q):
            if k<=1:continue
            groups={}
            for i in range(k):
                R=V[a][i],sum(((v>>i)&1)<<j for j,v in enumerate(V[(a+2)%3]))
                groups.setdefault(R,[]).append(i)
            options={tuple(W)for W in groups.values()if len(W)<k}
            options.update(tuple(range(s))for s in (1,k//2,k-1)if 0<s<k)
            for U in options:
                W=tuple(j for j in range(k)if j not in U)
                if U>W:continue
                q0,v0=subshape(Q,V,a,U);q1,v1=subshape(Q,V,a,W)
                r0,p0=cost(q0,v0,d-1);r1,p1=cost(q1,v1,d-1)
                if r0+r1<r:r=r0+r1;p=('split',a,U,q0,r0,p0,q1,r1,p1)
        return r,p
    r,t=cost(K,M,depth);return dict(rank=r,tree=t,cache=cost.cache_info()._asdict())

def solve(K,M,L,spread=2):
    Q=(2,2,2)
    T0=[('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])]
    T=[(f,support(tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in V),Q))for f,V in T0]
    B=leaf_cost(K,M,L)
    plan=None;checks=0
    @lru_cache(maxsize=24000)
    def cost(H,W):return leaf_cost(H,W,L)
    allocations=[tuple((v,k-v)for v in range(max(1,k//2-spread),min(k,k//2+spread+2)))for k in K]
    for W in product(*allocations):
        for f,G in T:
            V=[mapped_masks(M,O,W)for O in G];A=[cost(H,N)for H,N in V];r=sum(q for q,w in A);checks+=1
            if r<B[0]:B=r,'outer';plan=dict(stencil=f,widths=W,leaves=[(H,q,t)for (H,K),(q,t) in zip(V,A,strict=True)])
    return dict(shape=K,implicit_zero_sizes=[sum(a.bit_count()for a in Z)-sum(a.bit_count()for a in Y)for Z,Y in zip(saturated(K,M),M,strict=True)],cost=B[0],method=B[1],plan=plan,cases=checks,cache=cost.cache_info()._asdict())
def run():
    t0=time.monotonic();L=leaves();A=[]
    files=[
      '16x17x17_m2401_Q_B-E35-one-defect-three-bands-A8-B8-C8-certificate.json',
      '16x17x17_m2370_Q_B-E35-one-defect-rectangle-s4-B8-C8-tail-certificate.json',
      '16x17x17_m2382_Q_B-E35-one-defect-rectangle-s4-B8-C8-tail-small5-certificate.json',
      '29x33x33_m14680_Q_B-E51-dual-cohort-B8-C8-certificate.json',
      '38x39x39_m24322_Q_B-E35-one-defect-dual-cohort-B1-C5-tail-certificate.json',
      '44x45x45_m36148_Q_B-E35-one-defect-dual-cohort-B3-C16-tail-certificate.json']
    for f in files:
        J=json.loads((HERE/f).read_text());K=tuple(J['shape']);M=from_holes(K,[J.get(k+'_holes',[])for k in 'ABC']);R=solve(K,M,L)
        A.append(dict(certificate=f,archived=J['rank'],bounded_split=split_tree(K,M,L),**R));print(A[-1],flush=True)
    (HERE/'B-MASKED-HIERARCHY-PRICING-LOCAL-PILOT.json').write_text(json.dumps(dict(results=A,seconds=time.monotonic()-t0),indent=2)+'\n')
if __name__=='__main__':run()
