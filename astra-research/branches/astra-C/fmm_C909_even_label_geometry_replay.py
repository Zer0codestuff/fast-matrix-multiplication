from itertools import product
from random import Random

def field(n, poly):
    q=1<<n
    def raw(x,y):
        z=0
        while y:
            if y&1: z^=x
            y>>=1; x<<=1
            if x&q: x^=poly
        return z
    mul=[[raw(x,y) for y in range(q)] for x in range(q)]
    def power(x,n):
        z=1
        while n:
            if n&1:z=mul[z][x]
            n>>=1;x=mul[x][x]
        return z
    assert all(power(x,q-1)==1 for x in range(1,q))
    return q,mul,power

def m_add(x,y):return tuple(a+b for a,b in zip(x,y))
def m_neg(x):return tuple(-a for a in x)
def m_mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
Z=(0,0,0,0)
def m_sum(x):
    z=Z
    for a in x:z=m_add(z,a)
    return z

def local_tape():
    # Four affine functions over F2; x=0 and x=1 lower lanes, top lane=2.
    words=[(b,a^b) for a,b in product(range(2),repeat=2)]
    correction=[]
    Ls=[];Rs=[]
    for i in range(4):
        ag=[(j,l) for j in range(4) if j!=i for l in range(2) if words[j][l]==words[i][l]]
        assert len({j for j,l in ag})==len(ag)
        L=[(j,l,1) for j,l in ag]+[(i,2,1)]
        R=[(j,l,1) for j,l in ag]+[(i,2,-1)]
        coeff={}
        def add(key,v):coeff[key]=coeff.get(key,0)+v
        for l in range(2):
            for j,h in product(range(4),repeat=2):
                if words[i][l]==words[j][l]==words[h][l]:
                    add((j,l,h,l),1)
        for j,l,u in L:
            for h,p,v in R:
                add((j,l,h,p),-u*v)
        for j in range(4):
            for l,p in product(range(3),repeat=2):
                assert coeff.get((j,l,j,p),0)==(i==j and l==p)
        error={key:val for key,val in coeff.items() if key[0]!=key[2] and val}
        assert set(error.values()) <= {-1,1}
        correction.append(error); Ls.append(L);Rs.append(R)
    return words,Ls,Rs,correction

def run(n, poly, full_geometry, ring):
    q,mul,power=field(n,poly); r=1<<(n//2)
    bar=[power(x,r) for x in range(q)]
    base=[x for x in range(q) if bar[x]==x]
    assert len(base)==r
    norm=[mul[x][bar[x]] for x in range(q)]
    circle=[x for x in range(1,q) if norm[x]==1]
    assert len(circle)==r+1
    abs_trace={}
    for x in base:
        a=x;t=0
        for _ in range(n//2):
            t^=a;a=mul[a][a]
        assert t in (0,1);abs_trace[x]=t
    assert 1 in abs_trace.values()
    split_counts={}
    for mu in base[1:]:
        c={t:0 for t in base}
        for z in base[1:]:
            c[z^mul[mu][power(z,r-2)]]+=1
        split_counts[mu]=c
    ns_counts={mu:{t:0 for t in base} for mu in base[1:]}
    for z in range(1,q):ns_counts[norm[z]][z^bar[z]]+=1
    assert all(ns_counts[mu][t]+split_counts[mu][t]==2 for mu in base[1:] for t in base)
    for a in range(1,q):
        s=sum((-1)**abs_trace[mul[a][z]^bar[mul[a][z]]] for z in circle)
        kl=sum(((-1)**abs_trace[t])*count for t,count in split_counts[norm[a]].items())
        assert s==-kl and s*s<=4*r
    vt=base[2];V=(0,1,vt,vt^1)
    D={mul[v^u][v] for u,v in product(V,repeat=2) if u!=v}
    assert 0 in D and len(D)<=len(V)**2
    rng=Random(909+q)
    typedir=[circle[rng.randrange(len(circle))] for t in range(q)]
    S={t^mul[bar[typedir[t]]][v] for t in range(q) for v in V if v}
    if ring:
        a=[[tuple(rng.randint(-3,3) for _ in range(4)) for _ in range(3)] for i in range(q*q)]
        b=[[tuple(rng.randint(-3,3) for _ in range(4)) for _ in range(3)] for i in range(q*q)]
    data_bank={}; onmask_use=0; mismatches=0; geo_count=0; noncomm_count=0
    expected=[bytearray(q) for _ in range(q*q)]
    words,Ls,Rs,errors=local_tape()
    for t,s in enumerate(typedir):
        sv=[mul[s][v] for v in V]
        orbitseen=set()
        for a0 in range(q):
            if a0 in orbitseen: continue
            slopes=[a0^va for va in sv];orbitseen.update(slopes)
            xs=[bar[a]^t for a in slopes]
            assert len(set(slopes))==len(set(xs))==len(V)
            x0=xs[0]
            intercepts=range(q) if full_geometry else (rng.randrange(q),)
            for beta in intercepts:
                bs=[beta^mul[va][x0] for va in sv]
                ys=[mul[a][x]^b for a,x,b in zip(slopes,xs,bs)]
                for i in range(4):
                    w=slopes[i]*q+bs[i]
                    assert expected[w][xs[i]]==0
                    expected[w][xs[i]]=1
                    geo_count+=1
                    for j in range(4):
                        if j==i:continue
                        ty=xs[j]^bar[slopes[i]]
                        of=ys[j]^mul[slopes[i]][xs[j]]^bs[i]
                        assert ty==t^mul[bar[s]][V[j]^V[i]] and ty in S
                        assert of==mul[V[j]^V[i]][V[j]] and of in D
                        if of==0: onmask_use+=1
                if ring:
                    A=[a[ii*q+jj] for ii,jj in zip(slopes,bs)]
                    B=[b[ii*q+jj] for ii,jj in zip(xs,ys)]
                    X={(l,v):m_sum(A[j][l] for j in range(4) if words[j][l]==v) for l,v in product(range(2),repeat=2)}
                    Y={(l,v):m_sum(B[j][l] for j in range(4) if words[j][l]==v) for l,v in product(range(2),repeat=2)}
                    Q={key:m_mul(X[key],Y[key]) for key in X}
                    def lin(M, arr, sign=1):
                        return m_sum(M[j][l] if v==sign else m_neg(M[j][l]) for j,l,v in arr)
                    def cache(j,l,h,p):
                        key=(slopes[j]*q+bs[j],l,xs[h]*q+ys[h],p)
                        if key not in data_bank:data_bank[key]=m_mul(A[j][l],B[h][p])
                        return data_bank[key]
                    for i in range(4):
                        shared=m_sum(Q[l,words[i][l]] for l in range(2))
                        U,W=lin(A,Ls[i]),lin(B,Rs[i])
                        c=m_add(shared,m_neg(m_mul(U,W)))
                        for key,sg in errors[i].items():
                            z=cache(*key)
                            c=m_add(c,m_neg(z) if sg==1 else z)
                        if c!=m_sum(m_mul(A[i][l],B[i][l]) for l in range(3)):
                            mismatches+=1
                        if m_mul(U,W)!=m_mul(W,U):noncomm_count+=1
        assert len(orbitseen)==q
    if full_geometry:
        assert geo_count==q**3 and all(all(row) for row in expected)
        assert onmask_use==q**3*3//4
    assert mismatches==0 and onmask_use>0
    print(f"q={q} Kloosterman={q-1} norm/trace pairs={(r-1)*r} physical={geo_count} on-mask cross uses={onmask_use} |S|={len(S)} |D|={len(D)} ring outputs={geo_count if ring else 0} noncommuting private gates={noncomm_count} exact bank={len(data_bank)} mismatches={mismatches}")

run(4,0x13,True,True)
run(6,0x43,True,False)
run(8,0x11b,False,False)
