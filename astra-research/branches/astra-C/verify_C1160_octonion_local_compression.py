#!/usr/bin/env python3
"""Independent exact matrix certificates for local refinements of C1157."""
from itertools import product,combinations
from functools import reduce
from math import gcd,lcm
from fractions import Fraction as Q
from pathlib import Path
import json, random
from verify_C1157_octonion_rational_23_self_contained import A,F,D,E,H,shift,shifted,outer,fixed_exact,no_scaled_sum,target
P=1009

def rank(mat,p=P):
    z=[list(row) for row in mat]; r=0
    if not z:return 0
    for j in range(len(z[0])):
        i=next((i for i in range(r,len(z)) if z[i][j]%p),None)
        if i is None:continue
        z[r],z[i]=z[i],z[r]
        d=pow(z[r][j],-1,p)
        for k in range(r+1,len(z)):
            if z[k][j]%p:
                c=z[k][j]*d%p
                z[k][j:]=[(x-c*y)%p for x,y in zip(z[k][j:],z[r][j:])]
        r+=1
        if r==len(z):break
    return r

def rat_rref(mat):
    z=[list(map(Q,row)) for row in mat]; ps=[]
    for j in range(len(z[0])):
        r=len(ps)
        i=next((i for i in range(r,len(z)) if z[i][j]),None)
        if i is None:continue
        z[r],z[i]=z[i],z[r]
        a=z[r][j];z[r]=[x/a for x in z[r]]
        for k in range(len(z)):
            if k!=r and z[k][j]:
                b=z[k][j];z[k]=[x-b*y for x,y in zip(z[k],z[r])]
        ps+=[j]
        if len(ps)==len(z):break
    return z,ps

def inv(mat,p=P):
    n=len(mat); z=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(mat)]
    for j in range(n):
        i=next(i for i in range(j,n) if z[i][j]%p);z[j],z[i]=z[i],z[j]
        d=pow(z[j][j],-1,p);z[j]=[x*d%p for x in z[j]]
        for k in range(n):
            if k!=j and z[k][j]:
                c=z[k][j];z[k]=[(x-c*y)%p for x,y in zip(z[k],z[j])]
    return [row[n:] for row in z]

def mul(x,y,p=P):return [[sum(a*b for a,b in zip(row,col))%p for col in zip(*y)] for row in x]
def comm(x,y,p=P):return [[(a-b)%p for a,b in zip(r,s)] for r,s in zip(mul(x,y,p),mul(y,x,p))]

def combine(s,weights):return [[sum(w*sx[i][j] for w,sx in zip(weights,s)) for j in range(len(s[0][0]))] for i in range(len(s[0]))]

def support(j):return (((j+2)%7,j,j),(j,(j+4)%7,j),(j,j,(j+1)%7))

def localfive():
    # Any two omitted sites are related by cyclic translation and doubling+mode rotation.
    supp={q for j in range(2,7) for q in support(j)}
    footprint=[sorted({q[i] for q in supp}) for i in range(3)]
    assert [len(v) for v in footprint]==[7,7,6]
    s=[[[int((i,j,k) in supp) for j in range(7)] for i in range(7)] for k in footprint[2]]
    rng=random.Random(1160)
    for _ in range(1000):
        weights=[[rng.randint(-2,2) for _ in s] for __ in range(9)]
        raw=[combine(s,w) for w in weights]
        if rank(raw[0])<7:continue
        ii=inv(raw[0]);y=[mul(m,ii) for m in raw[1:]]
        cs=[comm(y[0],yj) for yj in y[1:]]
        if any(rank(c)!=4 for c in cs):continue
        n=len(cs);arr=[]
        for ell,M in enumerate(cs):
            for i in range(7):arr += [[int(i==j) for j in range(7)]+[(-M[i][j] if t==ell else 0) for t in range(n) for j in range(7)]]
        rr=rank(arr)
        if rr==7+4*n:
            return dict(site_support=sorted(supp),six_slice_labels=footprint[2],weights=weights,commutators_rank_mod_p=[4]*n,intersection_block_rank_mod_p=rr,intersection_block_shape=[7*n,7*(n+1)])
    raise AssertionError('no certificate')

def orbit_reps(n):
    seen=set()
    for sites in combinations(range(7),n):
        if sites in seen:continue
        yield sites
        seen.update(tuple(sorted((a*s+b)%7 for s in sites)) for a in (1,2,4) for b in range(7))

def smaller():
    out=[]
    rng=random.Random(116012)
    for n in range(1,5):
        for sites in orbit_reps(n):
            supp={q for j in sites for q in support(j)}
            axes=[sorted({q[i] for q in supp}) for i in range(3)]
            dims=[len(a) for a in axes]; flat=[]
            for i in range(3):
                j,k=(i+1)%3,(i+2)%3; sl=product(axes[j],axes[k])
                flat.append(rank([[int(any(t[i]==x and (t[j],t[k])==p for t in supp)) for x in axes[i]] for p in sl]))
            if max(flat)>=2*n:
                out.append(dict(sites=sites,dims=dims,flat=flat));continue
            hit=None
            for i in range(3):
                if dims[i]<5:continue
                j,k=(i+1)%3,(i+2)%3
                ss=list(combinations(range(5),2)); tt=list(combinations(range(5),3))
                rids={(b,K):x for x,(b,K) in enumerate(product(axes[k],tt))}
                cids={(b,K):x for x,(b,K) in enumerate(product(axes[j],ss))}
                for trial in range(5):
                    X=[[rng.randint(-2,2) for _ in range(5)] for __ in range(7)] if dims[i]>5 else [[int(x==l) for l in range(5)] for x in range(5)]
                    if dims[i]==5:X={x:X[l] for l,x in enumerate(axes[i])}
                    M=[[0]*len(cids) for _ in rids]
                    for u in supp:
                        for b in range(5):
                            for K in ss:
                                if b in K:continue
                                T=tuple(sorted(K+(b,))); sg=(-1)**sum(x<b for x in K)
                                M[rids[u[k],T]][cids[u[j],K]]+=sg*X[u[i]][b]
                    rr=rank(M)
                    if rr>6*(2*n-1):
                        hit=dict(sites=sites,dims=dims,flat=flat,koszul_rank_mod_p=rr,projected_mode=i);break
                if hit:break
            assert hit,(sites,dims,flat)
            out.append(hit)
    return out

def finite():
    s=[[[no_scaled_sum(F,i,j,k)+sum(w*outer(r,i,j,k) for w,r in fixed_exact()) for k in range(8)] for j in range(8)] for i in range(8)]
    assert rank(s[0])==8
    x=[mul(z,inv(s[0])) for z in s[1:]]
    for i,j in combinations(range(7),2):
        rr=rank(comm(x[i],x[j]))
        if rr>=2:return dict(base_slice=0,commutator_slices=[i+1,j+1],commutator_rank_mod_p=rr)
    raise AssertionError('no certificate')

def central():
    Dv=tuple(shift(a,d) for a,d in zip(A,D))
    def sh(i,g):return (i-1+g)%7+1 if i else 0
    reps=[t for t in product(range(8),repeat=3) if t==min(tuple(sh(i,g) for i in t) for g in range(7))]
    assert len(reps)==74
    # Jacobian of free tangent orbit, free regular orbit, arbitrary fixed tensor.
    J=[]; err=[]
    for tr in reps:
        r=[]
        for u in range(3):
            for m,k in product(range(3),range(8)):
                def perturb(X,m,k):return tuple(E[k] if i==m else x for i,x in enumerate(X))
                if u==2:val=no_scaled_sum(perturb(F,m,k),*tr)
                elif u==1:
                    val=no_scaled_sum(tuple(E[k] if i==m else x for i,x in enumerate(A)),*tr)
                else:
                    val=sum(no_scaled_sum(tuple(E[k] if i==m else Dv[i] if i==n else x for i,x in enumerate(A)),*tr) for n in range(3) if n!=m)
                r.append(val)
        fixed=[int(all((i!=0)==b for i,b in zip(tr,bits))) for bits in product(range(2),repeat=3)]
        J.append(r+fixed); err.append(no_scaled_sum(Dv,*tr))
    JT=list(zip(*J)); zz,ps=rat_rref(JT); dd=rank([r+[e] for r,e in zip(J,err)])
    z8=(0,)*8
    gauge=[]
    def pack(a=None,d=None,f=None,q=None):
        return [v for u in (a,d,f) for row in (u or (z8,)*3) for v in row]+list(q or z8)
    for i in range(3):
        gauge+=[pack(a=tuple(a if j==i else z8 for j,a in enumerate(A)),d=tuple(z8 if j==i else tuple(-v for v in d) for j,d in enumerate(Dv)))]
    for i in range(2):
        gauge+=[pack(d=tuple(a if j==i else tuple(-v for v in a) if j==2 else z8 for j,a in enumerate(A)))]
        gauge+=[pack(f=tuple(f if j==i else tuple(-v for v in f) if j==2 else z8 for j,f in enumerate(F)))]
    def basis(m,i,j):
        if m==0:return int(i==j==0)
        if m==1:return int(i==0 and j!=0)
        if m==2:return int(i!=0 and j==0)
        return int(i!=0 and j!=0 and (i-j)%7==m-3)
    Bs=[[[basis(m,i,j) for j in range(8)] for i in range(8)] for m in range(10)]
    def apply(g,x):return tuple(sum(a*b for a,b in zip(row,x)) for row in g)
    trbits=list(product(range(2),repeat=3))
    Lie=[]
    for t,b in product(range(3),range(10)):
        M=Bs[b]
        vals=[]
        for tr in reps:
            vals+=[sum(M[tr[t]][i]*target(*(tr[:t]+(i,)+tr[t+1:])) for i in range(8))]
        def applies(X):return tuple(apply(M,x) if j==t else z8 for j,x in enumerate(X))
        q=[sum(w*outer(tuple(apply(M,x) if j==t else x for j,x in enumerate(X)),*tr) for w,X in fixed_exact()) for tr in trbits]
        Lie.append((vals,pack(applies(A),applies(Dv),applies(F),q)))
    zlie,slie=rat_rref(list(zip(*(u[0] for u in Lie))))
    lie_dimension=30-len(slie)
    for j in set(range(30))-set(slie):
        v=[Q(0)]*30;v[j]=1
        for i,k in enumerate(slie):v[k]=-zlie[i][j]
        assert all(not sum(a*b for a,b in zip(v,col)) for col in zip(*(u[0] for u in Lie)))
        gauge.append([sum(a*b for a,b in zip(v,col)) for col in zip(*(u[1] for u in Lie))])
    assert all(not sum(a*b for a,b in zip(g,row)) for g in gauge for row in J)
    _,gs=rat_rref(gauge)
    assert len(gs)==80-len(ps)==11
    print('central gauge directions rank',len(gs),'commuting target Lie dimension',lie_dimension)
    print('central rank exact, augmented modular',len(ps),dd)
    witness=None
    for free in set(range(74))-set(ps):
        v=[Q(0)]*74;v[free]=1
        for i,j in enumerate(ps):v[j]=-zz[i][free]
        s=sum(b*e for b,e in zip(v,err))
        if s:
            a=lcm(*(x.denominator for x in v)); ww=[int(x*a) for x in v]
            b=reduce(gcd,ww);ww=[i//b for i in ww]
            assert all(not sum(a*b for a,b in zip(ww,c)) for c in JT)
            witness=dict(nonzero_covector=[(tr,v) for tr,v in zip(reps,ww) if v],nonzero_error_value=sum(a*b for a,b in zip(ww,err)))
            break
    return dict(jacobian_shape=[len(J),len(J[0])],jacobian_rank_Q=len(ps),augmented_rank_mod_p=dd,stabilizer_commuting_lie_dim=lie_dimension,all_gauge_rank_Q=len(gs),witness=witness)

if __name__=='__main__':
    j=dict(p=P,localfive=localfive(),smaller=smaller(),finite9=finite(),central=central())
    Path('C-FMM-1160-EXACT-LOCAL-OBSTRUCTIONS.json').write_text(json.dumps(j,indent=2)+'\n')
    print({k:({l:v for l,v in d.items() if l not in ('weights','site_support','witness')}) for k,d in j.items() if isinstance(d,dict)})
