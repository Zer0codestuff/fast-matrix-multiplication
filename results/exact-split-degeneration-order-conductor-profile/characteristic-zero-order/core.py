#!/usr/bin/env python3
"""Exact modular Catalecticant -> Macaulay -> eigenproblem -> tensor recovery.
All arithmetic exact; planted labels are used only to generate inputs and verify output.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import comb, prod
import json, random
P = 1009

@lru_cache(None)
def mons(n,d):
    return tuple(combinations_with_replacement(range(n),d))

def mulmon(a,b):
    return tuple(sorted(a+b))

def ev(point,mon):
    return prod(point[i] for i in mon)%P

def sp(row):
    return {i:x%P for i,x in enumerate(row) if x%P}

def axpy(v,w,c):
    for i,x in w.items():
        y=(v.get(i,0)+c*x)%P
        if y: v[i]=y
        else: v.pop(i,None)

def echelon(rows):
    E={}
    for row in rows:
        v=dict(row)
        while v:
            j=min(v)
            if j in E:
                axpy(v,E[j],-v[j])
            else:
                a=pow(v[j],-1,P)
                E[j]={i:x*a%P for i,x in v.items()}
                break
    return E

def kernel(E,n):
    U=[]
    for j in range(n):
        if j in E: continue
        v={j:1}
        for p,w in sorted(E.items(),reverse=True):
            z=-sum(c*v.get(i,0) for i,c in w.items() if i!=p)%P
            if z: v[p]=z
        U.append(v)
    return U

def reduce(E,free,v):
    v=dict(v)
    for j in sorted(E):
        if j in v: axpy(v,E[j],-v[j])
    assert all(j in free for j in v)
    return [v.get(j,0) for j in free]

def ident(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def transpose(A): return [list(z) for z in zip(*A)]
def mm(A,B):
    bt=transpose(B)
    return [[sum(x*y for x,y in zip(a,b))%P for b in bt] for a in A]
def mv(A,v): return [sum(x*y for x,y in zip(a,v))%P for a in A]
def lincomb(M,coeff):
    return [[sum(c*A[i][j] for c,A in zip(coeff,M))%P for j in range(len(M[0][0]))] for i in range(len(M[0]))]
def inv(A):
    n=len(A); aug=[a+b for a,b in zip(A,ident(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if aug[i][j]%P)
        aug[j],aug[i]=aug[i],aug[j]
        b=pow(aug[j][j],-1,P); aug[j]=[x*b%P for x in aug[j]]
        for i in range(n):
            if i==j: continue
            c=aug[i][j]
            if c: aug[i]=[(x-c*y)%P for x,y in zip(aug[i],aug[j])]
    assert [a[:n] for a in aug]==ident(n)
    return [a[n:] for a in aug]

def solve_rect(A,b):
    n=len(A[0]); E=echelon(sp(row+[y]) for row,y in zip(A,b)); assert list(sorted(E))==list(range(n))
    x=[0]*n
    for p,w in sorted(E.items(),reverse=True):
        x[p]=(w.get(n,0)-sum(c*x[i] for i,c in w.items() if p<i<n))%P # [A|b]
    assert mv(A,x)==[y%P for y in b]
    return x

def charpoly(A):
    n=len(A); traces=[]; X=ident(n)
    for _ in range(n):
        X=mm(A,X); traces.append(sum(X[i][i] for i in range(n))%P)
    coeff=[1]
    for j in range(1,n+1):
        coeff.append(-sum(coeff[j-i]*traces[i-1] for i in range(1,j+1))*pow(j,-1,P)%P)
    return coeff

def polval_desc(c,x):
    y=0
    for a in c: y=(y*x+a)%P
    return y

def macaulay(n,h,d,K):
    mh=mons(n,h); md=mons(n,d); off={m:i for i,m in enumerate(md)}
    def rows():
        for k in K:
            for m in mons(n,d-h):
                yield {off[mulmon(m,mh[i])]:a for i,a in k.items()}
    E=echelon(rows()); free=[i for i in range(len(md)) if i not in E]
    return E,free, len(K)*len(mons(n,d-h))

def planted(n,h,L):
    block=[i%L for i in range(n)]
    sets=[I for I in combinations(range(n),h) if len({block[i] for i in I})==h]
    return [tuple(int(i in I) for i in range(n)) for I in sets]

def run(n,h,L,mode,delete,seed):
    rng=random.Random(seed)
    pts=planted(n,h,L)
    if delete:
        rng.shuffle(pts); pts=pts[:-delete]
    r=len(pts)
    if mode=='mixed':
        while True:
            G=[[rng.randrange(P) for _ in range(n)] for _ in range(n)]
            if len(echelon(map(sp,G)))!=n: continue
            test=[tuple(mv(G,p)) for p in pts]
            if all(sum(p)%P for p in test): pts=test; break
    elif mode=='generic':
        pts=[]
        while len(pts)<r:
            z=tuple(rng.randrange(P) for _ in range(n))
            if sum(z)%P and z not in pts: pts.append(z)
    weights=[rng.randrange(1,P) for _ in pts]
    m2h=mons(n,2*h); mh=mons(n,h)
    moment={m:sum(w*ev(z,m) for w,z in zip(weights,pts))%P for m in m2h}
    C=[[moment[mulmon(a,b)] for b in mh] for a in mh]
    EC=echelon(map(sp,C)); assert len(EC)==r
    K=kernel(EC,len(mh)); assert len(K)==len(mh)-r
    # Verify actual degree-h catalecticant kernel equals planted vanishing kernel.
    evalh=[[ev(z,m) for m in mh] for z in pts]
    assert len(echelon(map(sp,evalh)))==r
    assert all(sum(a*row[j] for j,a in k.items())%P==0 for k in K for row in evalh)
    D=L+1; ED,fd,rowsD=macaulay(n,h,D,K); EE,fe,rowsE=macaulay(n,h,D+1,K)
    assert len(fd)==len(fe)==r, (n,h,L,mode,len(fd),len(fe),r)
    md=mons(n,D); me=mons(n,D+1); off={m:i for i,m in enumerate(me)}
    # All actual ideal rows vanish at planted points, and evaluation quotients are full rank.
    for E,ms,free in ((ED,md,fd),(EE,me,fe)):
        assert len(echelon(sp([ev(z,ms[j]) for j in free]) for z in pts))==r
        assert all(sum(a*ev(z,ms[j]) for j,a in v.items())%P==0 for v in E.values() for z in pts)
    T=[]
    for i in range(n):
        cols=[reduce(EE,fe,{off[mulmon(md[j],(i,))]:1}) for j in fd]
        T.append(transpose(cols))
    TH=lincomb(T,[1]*n); THinv=inv(TH)
    M=[mm(THinv,X) for X in T]
    assert lincomb(M,[1]*n)==ident(r)
    assert all(mm(A,B)==mm(B,A) for A in M for B in M)
    # Find separating moment-curve combination using only computed matrices.
    for t in range(P):
        Z=lincomb(M,[pow(t,i,P) for i in range(n)])
        f=charpoly(Z); roots=[a for a in range(P) if polval_desc(f,a)==0]
        if len(roots)==r: break
    else: raise AssertionError('no simple-spectrum separator')
    output=[]
    for l in roots:
        A=[[ (Z[i][j]-l*int(i==j))%P for j in range(r)] for i in range(r)]
        ker=kernel(echelon(map(sp,A)),r); assert len(ker)==1
        v=[ker[0].get(i,0) for i in range(r)]
        j=next(i for i,x in enumerate(v) if x); s=pow(v[j],-1,P)
        point=tuple(mv(B,v)[j]*s%P for B in M)
        assert sum(point)%P==1
        assert all(mv(B,v)==[a*x%P for x in v] for a,B in zip(point,M))
        output.append(point)
    assert len(set(output))==r
    Mweights=[[ev(z,m) for z in output] for m in m2h]
    outweights=solve_rect(Mweights,[moment[m] for m in m2h])
    truth={tuple(x*pow(sum(z),-1,P)%P for x in z):w*pow(sum(z),2*h,P)%P for w,z in zip(weights,pts)}
    assert dict(zip(output,outweights))==truth
    # Actual root-free construction via cyclic basis and trace equations.
    powers=[ident(r)]
    for i in range(1,r+1): powers.append(mm(powers[-1],Z))
    for z in range(P):
        v=[pow(z,i,P) for i in range(r)]
        Kcyc=transpose([mv(A,v) for A in powers[:r]])
        if len(echelon(map(sp,Kcyc)))==r: break
    else: raise AssertionError('no cyclic vector')
    Ki=inv(Kcyc)
    last=mv(Ki,mv(powers[r],v))
    assert [1]+[-x%P for x in reversed(last)]==f
    qs=[mv(Ki,mv(B,v)) for B in M]
    assert all([sum(a*pow(l,i,P) for i,a in enumerate(q))%P for l in roots]==[u[j] for u in output] for j,q in enumerate(qs))
    @lru_cache(None)
    def moment_op(mon):
        if not mon: return ident(r)
        return mm(M[mon[-1]],moment_op(mon[:-1]))
    def traceprod(A,B):
        return sum(A[i][j]*B[j][i] for i in range(r) for j in range(r))%P
    linear=[[traceprod(A,moment_op(mon)) for A in powers[:r]] for mon in m2h]
    scoeff=solve_rect(linear,[moment[mon] for mon in m2h])
    assert [sum(a*pow(l,i,P) for i,a in enumerate(scoeff))%P for l in roots]==outweights
    return dict(n=n,h=h,L=L,mode=mode,delete=delete,r=r,cat=len(mh),kernel=len(K),degrees=[D,D+1],macaulay_columns=[rowsD,rowsE],macaulay_rows=[len(md),len(me)],macaulay_ranks=[len(ED),len(EE)],evaluation_ideal_checks=r*(len(ED)+len(EE)),commutations=n*n,separator=t,eigenlines=r,reconstructed_moments=len(m2h),root_indexed_polynomials=n+1)


def main():
    cases=[]
    # Full and deleted transversal sets, coordinate-mixed equivalent witnesses, independent random points.
    configs=[(4,2,2,'witness',0),(5,2,3,'witness',0),(6,2,3,'witness',3),(6,2,3,'mixed',0),(6,2,3,'generic',2),
             (5,3,3,'witness',0),(6,3,3,'mixed',2),(5,3,4,'witness',1),(5,3,4,'generic',2),
             (5,2,5,'witness',0),(5,2,5,'generic',2)]
    for i,c in enumerate(configs): cases.append(run(*c,seed=1729+31*i))
    # Exact existence/coverage counts for substantially larger fixed configurations.
    large=[]
    for n,h,L in ((1000,2,20),(2000,3,50),(4000,4,100),(8000,5,200)):
        b=[n//L+int(j<n%L) for j in range(L)]
        ec=[1]+[0]*h
        for x in b:
            for k in range(h,0,-1): ec[k]+=x*ec[k-1]
        R=ec[h]; N=comb(n+h-1,h)
        assert R<=N and R>0
        large.append(dict(n=n,h=h,L=L,R=R,catalecticant=N,degree=L+1,missing=N-R))
    print(json.dumps(dict(prime=P,cases=cases,large_exact_counts=large,total_moments=sum(c['reconstructed_moments'] for c in cases),total_eigenlines=sum(c['eigenlines'] for c in cases),total_ideal_evaluations=sum(c['evaluation_ideal_checks'] for c in cases)),sort_keys=True,indent=2))
if __name__=='__main__': main()
