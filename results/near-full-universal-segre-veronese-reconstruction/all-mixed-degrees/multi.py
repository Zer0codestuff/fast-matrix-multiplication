#!/usr/bin/env python3
"""Actual exact multigraded Macaulay ranks, full common eigensystem,
root-indexed reconstruction, and local witness identities. No external dependencies.
"""
from core import P, mons, sp, echelon, kernel, reduce, transpose, ident, mm, mv, lincomb, inv, charpoly, polval_desc, solve_rect
from itertools import product, combinations
from functools import lru_cache
from math import comb, prod
import random, json

@lru_cache(None)
def mmons(ns,ds): return tuple(product(*(mons(n,d) for n,d in zip(ns,ds))))

def mul(a,b): return tuple(tuple(sorted(i+j)) for i,j in zip(a,b))

def ev(p,m): return prod(pj[i] for pj,mj in zip(p,m) for i in mj)%P

def basis_unit(k,j,i): return tuple((i,) if l==j else () for l in range(k))

def mk_macaulay(ns,hs,ds,K):
    mh=mmons(ns,hs); md=mmons(ns,ds); off={m:i for i,m in enumerate(md)}
    multipliers=mmons(ns,tuple(d-h for d,h in zip(ds,hs)))
    E=echelon({off[mul(m,mh[i])]:a for i,a in row.items()} for row in K for m in multipliers)
    free=[i for i in range(len(md)) if i not in E]
    return E,free,len(K)*len(multipliers)

def witness_sets(ns,hs,Ls):
    return list(product(*[[I for I in combinations(range(n),h) if len({i%L for i in I})==h] for n,h,L in zip(ns,hs,Ls)]))

def row_value(m,I,hs,nuisance,delta):
    sizes=[len(set(mj)) for mj in m]
    if not all(set(mj)<=set(Ij) for mj,Ij in zip(m,I)): return 0
    defect=[j for j,(a,b) in enumerate(zip(sizes,hs)) if a!=b]
    return (1+delta)%P if nuisance and len(defect)==1 and sizes[defect[0]]==hs[defect[0]]-1 else 1

def little_identity(ns,hs,Ls,E,s,delta):
    # Verify the literal (2) pairings for all choices at each selected target tuple.
    checked=0; rankchecks=0
    for A in E:
        for j,h in enumerate(hs):
            for i in A[j]:
                for B in combinations([u for u in A[j] if u!=i],h-2):
                    S=tuple(sorted((i,)+B)); base=list(A)
                    base[j]=tuple(sorted((i,i)+B)); terms={tuple(base):h}
                    for v in range(ns[j]):
                        b=list(A); b[j]=tuple(sorted((i,v)+B)); b=tuple(b); terms[b]=terms.get(b,0)-1
                    for t,I in enumerate(E):
                        if t>=s and set(S)<=set(I[j]) and all(I[l]==A[l] for l in range(len(ns)) if l!=j):
                            terms[I]=terms.get(I,0)-delta
                    for t,I in enumerate(E):
                        assert sum(c*row_value(m,I,hs,t>=s,delta) for m,c in terms.items())%P==0
                        checked+=1
    # Verify the exact repeated-system ranks on all small admissible supports.
    Eset=set(E); nuisance=set(E[s:]); planted=set(E[:s]);
    parts=[[A for t in range(h,L+1) for A in combinations(range(n),t) if len({i%L for i in A})==t] for n,h,L in zip(ns,hs,Ls)]
    for A in product(*parts):
        if any(I not in Eset for I in product(*(list(combinations(Aj,h)) for Aj,h in zip(A,hs)))): continue
        for j,h in enumerate(hs):
            t=len(A[j]); C=tuple(tuple(A[l][:hs[l]]) for l in range(len(ns)))
            if t==h and any(len(A[l])!=hs[l] for l in range(len(ns))): continue
            M=[]
            for idx,i in enumerate(A[j]):
                if t==h: B=set(A[j])-{A[j][(idx+1)%t]}
                else: B={i}|set([u for u in A[j] if u!=i][:h-2])
                line=[]
                for v in A[j]:
                    I=list(C); I[j]=tuple(sorted(B|{v})); I=tuple(I)
                    e=int(v not in B and I in nuisance)
                    line.append((h*int(i==v)-1-delta*e)%P)
                M.append(line)
            rank=len(echelon(map(sp,M)))
            assert rank==(t-1 if t==h and A in planted else t),(A,j,t,rank)
            rankchecks+=1
    return checked,rankchecks

def run(ns,hs,Ls,R,s,seed,mode):
    rng=random.Random(seed); k=len(ns); delta=pow(10*(1+max(Ls))**2,-1,P)
    E=witness_sets(ns,hs,Ls); rng.shuffle(E); E=E[:R]; mh=mmons(ns,hs)
    pts=[]; W=[]; direct=[0,0]
    if mode=='witness':
        for a,I in enumerate(E):
            W.append(sp([row_value(m,I,hs,a>=s,delta) for m in mh]))
            if a<s: pts.append(tuple(tuple(int(i in Ij) for i in range(n)) for n,Ij in zip(ns,I)))
        direct=little_identity(ns,hs,Ls,E,s,delta)
    else:
        for a in range(s):
            while True:
                z=tuple(tuple(rng.randrange(P) for _ in range(n)) for n in ns)
                if all(sum(zj)%P for zj in z): break
            pts.append(z); W.append(sp([ev(z,m) for m in mh]))
        W.extend(sp([rng.randrange(P) for _ in mh]) for _ in range(R-s))
    # In pure case actually synthesize the input tensor, take its observed middle catalecticant.
    weights=[]; moments={}; m2h=mmons(ns,tuple(2*h for h in hs))
    if s==R and s:
        weights=[rng.randrange(1,P) for _ in pts]
        moments={m:sum(w*ev(z,m) for w,z in zip(weights,pts))%P for m in m2h}
        C=[[moments[mul(a,b)] for b in mh] for a in mh]
        assert len(echelon(map(sp,C)))==R
        # All observed C rows in the actual planted subspace, rank equal.
        Eobs=echelon(iter(W+list(map(sp,C)))); assert len(Eobs)==R
        W=list(map(sp,C))
    E0=echelon(W); assert len(E0)==R; K=kernel(E0,len(mh))
    D=tuple(L+1 for L in Ls); ds=[D]+[tuple(d+int(j==l) for l,d in enumerate(D)) for j in range(k)]
    info=[mk_macaulay(ns,hs,d,K) for d in ds]
    assert all(len(free)==s for _,free,_ in info), (ns,hs,Ls,R,s,mode,[len(b) for _,b,_ in info])
    maps=[]; ideal_evals=0
    for d,(Ec,free,_) in zip(ds,info):
        md=mmons(ns,d)
        if s:
            assert len(echelon(sp([ev(z,md[i]) for i in free]) for z in pts))==s
            assert all(sum(a*ev(z,md[i]) for i,a in row.items())%P==0 for row in Ec.values() for z in pts)
            ideal_evals+=s*len(Ec)
    separator=None; cyclic=None; found=[]; momentchecks=0
    if s:
        ED,fd,_=info[0]; md=mmons(ns,D)
        for j,n in enumerate(ns):
            E1,fe,_=info[j+1]; me=mmons(ns,ds[j+1]); idx={m:i for i,m in enumerate(me)}
            T=[]
            for i in range(n): T.append(transpose([reduce(E1,fe,{idx[mul(md[a],basis_unit(k,j,i))]:1}) for a in fd]))
            H=inv(lincomb(T,[1]*n)); M=[mm(H,B) for B in T]; assert lincomb(M,[1]*n)==ident(s); maps.extend(M)
        assert all(mm(A,B)==mm(B,A) for A in maps for B in maps)
        for t in range(P):
            Z=lincomb(maps,[pow(t,i,P) for i in range(sum(ns))]); f=charpoly(Z); roots=[l for l in range(P) if polval_desc(f,l)==0]
            if len(roots)==s: separator=t; break
        else: raise AssertionError('separator')
        for l in roots:
            Ec=echelon(sp([(Z[i][j]-l*int(i==j))%P for j in range(s)]) for i in range(s)); ker=kernel(Ec,s); assert len(ker)==1; v=[ker[0].get(i,0) for i in range(s)]; jj=next(i for i,x in enumerate(v) if x); z=[mv(B,v)[jj]*pow(v[jj],-1,P)%P for B in maps]; assert all(mv(B,v)==[c*x%P for x in v] for B,c in zip(maps,z)); off=0; pt=[]
            for n in ns: pt.append(tuple(z[off:off+n])); off+=n
            found.append(tuple(pt))
        truth=[tuple(tuple(x*pow(sum(zj),-1,P)%P for x in zj) for zj in z) for z in pts]; assert sorted(found)==sorted(truth)
        powers=[ident(s)]
        for i in range(1,s+1): powers.append(mm(powers[-1],Z))
        for t in range(P):
            v=[pow(t,i,P) for i in range(s)]; Ky=transpose([mv(A,v) for A in powers[:s]])
            if len(echelon(map(sp,Ky)))==s: cyclic=t; break
        else: raise AssertionError('cyclic')
        Ki=inv(Ky); last=mv(Ki,mv(powers[s],v)); assert [1]+[-x%P for x in reversed(last)]==f
        q=[mv(Ki,mv(A,v)) for A in maps]
        assert all([sum(a*pow(l,i,P) for i,a in enumerate(qj))%P for l in roots]==[sum(pt,())[j] for pt in found] for j,qj in enumerate(q))
        if s==R:
            # Actual root-free trace solver for the recovered multigraded weights.
            offsets=[sum(ns[:j]) for j in range(k)]
            @lru_cache(None)
            def op(mon):
                L=list(mon)
                for j in range(k):
                    if L[j]:
                        i=L[j][-1]; L[j]=L[j][:-1]; return mm(maps[offsets[j]+i],op(tuple(L)))
                return ident(s)
            def traceprod(A,B): return sum(A[i][j]*B[j][i] for i in range(s) for j in range(s))%P
            linear=[[traceprod(B,op(m)) for B in powers[:s]] for m in m2h]
            coeff=solve_rect(linear,[moments[m] for m in m2h]); ww=[sum(a*pow(l,i,P) for i,a in enumerate(coeff))%P for l in roots]
            truthweights={pt:w*prod(pow(sum(zj),2*h,P) for zj,h in zip(z,hs))%P for pt,w,z in zip(truth,weights,pts)}
            assert dict(zip(found,ww))==truthweights
            assert all(sum(w*ev(z,m) for w,z in zip(ww,found))%P==moments[m] for m in m2h); momentchecks=len(m2h)
    return dict(ns=ns,hs=hs,Ls=Ls,R=R,s=s,mode=mode,degree_vectors=ds,rows=[len(mmons(ns,d)) for d in ds],columns=[x[2] for x in info],ranks=[len(x[0]) for x in info],direct_corrected_pairings=direct[0],local_repeated_rank_checks=direct[1],ideal_evaluations=ideal_evals,separator=separator,cyclic=cyclic,recovered=len(found),moments=momentchecks)

def main():
    cases=[]
    cfg=[((5,),(3,),(4,),7),((5,),(4,),(5,),5),((6,),(2,),(3,),10),((3,3),(2,2),(2,2),4),((3,4),(2,3),(2,3),4),((4,3),(2,2),(3,2),8)]
    for c,(ns,hs,Ls,R) in enumerate(cfg):
        # Every extreme and nontrivial middle case, plus independent generic inputs.
        for s in sorted({0,1,R//2,R}):
            cases.append(run(ns,hs,Ls,R,s,1729+c*103+s,'witness'))
        for s in (R//2,R): cases.append(run(ns,hs,Ls,R,s,1729+c*103+s,'generic'))
    large=[]
    for ns,hs,Ls in [((1000,),(3,),(50,)),((1000,800),(2,3),(30,40)),((1000,1200,1400),(2,3,4),(30,60,100))]:
        R=M=1
        for n,h,L in zip(ns,hs,Ls):
            z=[1]+[0]*h
            for j in range(L):
                a=n//L+int(j<n%L)
                for i in range(h,0,-1): z[i]+=a*z[i-1]
            R*=z[h]; M*=comb(n+h-1,h)
        large.append(dict(ns=ns,hs=hs,Ls=Ls,R=R,M=M,deficit=M-R))
    print(json.dumps(dict(prime=P,cases=cases,large_exact_counts=large,total_recovered=sum(c['recovered'] for c in cases),total_moments=sum(c['moments'] for c in cases),total_corrected_pairings=sum(c['direct_corrected_pairings'] for c in cases),total_repeated_rank_checks=sum(c['local_repeated_rank_checks'] for c in cases),total_ideal_evaluations=sum(c['ideal_evaluations'] for c in cases)),sort_keys=True,indent=2))
if __name__=='__main__': main()
