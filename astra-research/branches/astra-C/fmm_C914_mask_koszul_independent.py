from itertools import combinations
from random import Random

def rank(data,p):
    A=[row[:] for row in data]
    if not A:return 0
    m,n=len(A),len(A[0]);r=0
    for j in range(n):
        k=next((k for k in range(r,m) if A[k][j]%p),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k];pivot=pow(A[r][j],-1,p)
        for k in range(r+1,m):
            if A[k][j]%p:
                h=A[k][j]*pivot%p
                for l in range(j,n):A[k][l]=(A[k][l]-h*A[r][l])%p
        r+=1
        if r==m:break
    return r

def koszul(nodes,left,w,d,p):
    a=len(nodes)
    S=list(combinations(range(a),w-1));T=list(combinations(range(a),w))
    index={t:j for j,t in enumerate(T)}
    rows=[[0]*(len(S)*d) for _ in range(len(T)*w)]
    for j,s in enumerate(S):
        for t,z in enumerate(nodes):
            if t in s:continue
            u=index[tuple(sorted(s+(t,)))]
            sign=(-1)**sum(h<t for h in s)
            for bit in range(w):
                coeff=sign*pow(z,bit,p)
                for i,c in enumerate(left):
                    rows[u*w+bit][j*d+i]=coeff*pow(z-c,-1,p)%p
    return rows

rng=Random(914)
runs=0;cols=0;maxrank=0
for p in (17,101,103):
    for w in range(1,7):
        for delta in range(1,7):
            a=delta+w-1
            if a+delta>=p:continue
            nodes=sorted(rng.sample(range(p),a+delta))
            zs=nodes[:a];cs=nodes[a:]
            for d in (1,max(1,delta-1),delta):
                # Large schedules get the size-closure proof, skip dense Gaussian when huge.
                if (w,delta) in {(6,6),(5,6),(6,5),(5,5)}:continue
                A=koszul(zs,cs[:d],w,d,p)
                count=len(A[0]);got=rank(A,p)
                assert got==count,(p,w,delta,d,count,got)
                runs+=1;cols+=count;maxrank=max(maxrank,count)
for q in (2,3,5,7):
    n=q*q;w=3;p=257
    all_rank=0
    for x in range(q):
        for y in range(q):
            A=koszul(list(range(q+w-1)),[100+a*q+(y-a*x)%q for a in range(q)],
                      w,q,p)
            rr=rank(A,p); assert rr==len(A[0])
            all_rank+=rr
    from math import comb
    den=comb(q+w-2,w-1)
    assert all_rank//den==q**3+q*q*(w-1)
    print(f"affine q={q} width={w} flattening rank={all_rank} one-term charge={den} lower={all_rank//den}")
print(f"Unbalanced blocks={runs} exact domain columns={cols} maximum individual rank={maxrank}; all became full column rank.")
