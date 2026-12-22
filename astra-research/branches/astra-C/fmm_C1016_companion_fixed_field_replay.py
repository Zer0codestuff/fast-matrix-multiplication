#!/usr/bin/env python3
"""Check exact finite head capacities and a nontrivial scalar descent of C1011."""
import itertools, json
from fmm_C1011_companion_kernel_replay import rank,proj
from fmm_C1015_companion_matroid_replay import basis_kernel,extpass

def matdet(a,p):return (a[0]*a[3]-a[1]*a[2])%p

def triples(p):
    P=list(proj(p,4))
    RR=[]
    for typ in (False,True):
        L=[a for a in P if bool(matdet(a,p))==typ]
        normals=[a for a in P if matdet(a,p)]
        rr={a:0 for a in L}
        count=0
        triples=[]
        for n in normals:
            T=[a for a in L if sum(x*y for x,y in zip(a,n))%p==0]
            for comb in itertools.combinations(T,3):
                if rank(comb,p)==3:
                    count+=1
                    triples.append(comb)
                    for a in comb:rr[a]+=1
        assert len(set(rr.values()))==1
        g=next(iter(rr.values()))
        assert g>0
        RR.append((len(L),count,g) if p!=2 else (len(L),count,g,triples))
    Q=len(P)
    for h in (3,12):
        d=(Q-1)*h//3
        for s in (1,2,3):
            for gamma in range(5-s):
                if gamma>4-s: break
                assert (Q-(p**gamma-1)//(p-1))*h>=s*(d+4-gamma-s)
    return RR

def fm(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return v

def rk4(M):
    M=[list(x)for x in M]
    n=len(M)
    r=0
    for j in range(len(M[0])):
        h=next((k for k in range(r,n)if M[k][j]),None)
        if h is None:continue
        M[r],M[h]=M[h],M[r]
        q=M[r][j]
        iq=next(i for i in range(1,4)if fm(q,i)==1)
        M[r]=[fm(iq,x)for x in M[r]]
        for k in range(r+1,n):
            q=M[k][j]
            M[k]=[x^fm(q,y)for x,y in zip(M[k],M[r])]
        r+=1
        if r==n:break
    return r

def scalar_descent_fixture():
    # The d=4 optimal-rich evaluator with one kernel direction, then twist R over F4.
    eq=[]
    for s in range(4):
        for i in range(4):
            if s!=i:eq.append(([int(j==i)for j in range(4)],[int(j==s)for j in range(4)]))
    for s in range(3):
        v=[int(j in (s,s+1))for j in range(4)]
        eq.append(([1]*4,v))
    trace_seed=[[a*r for a in v for r in u]for u,v in eq]
    assert rank(trace_seed,2)==15
    twists=[1,2,3,2]
    C=[]
    for rho,a in eq:
        T=[fm(x,y) for x,y in zip(rho,twists)]
        images=[fm(c,f) for c in T for f in (1,2)]
        for bit in (1,2):
            R=[int(bool(c&bit)) for c in images]
            C.append([x*y for x in a for y in R])
    K=basis_kernel(C,2)
    assert len(K)==2 and rank(C,2)==30
    assert extpass(K,8,2,[(0,1),(2,3)]) and extpass(K,8,2,[(0,2),(1,3)])
    for c in [(1,t)for t in range(4)]+[(0,1)]:
        M=[[fm(c[0],K[0][i*8+j])^fm(c[1],K[1][i*8+j])for j in range(8)]for i in range(4)]
        assert rk4(M)==4
    return dict(extension=4,d=8,r=30,projective_pencils_in_F4=5,ext_both=True)

if __name__=="__main__":
    xs=[]
    for p in (2,3,5,7):
        R=triples(p)
        xs.append(dict(p=p, types=[list(v[:3])for v in R]))
    print(json.dumps(dict(head_tripling=xs,descent=scalar_descent_fixture()),indent=2))
    print("ALL PASS")
