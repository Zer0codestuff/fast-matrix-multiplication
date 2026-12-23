"""Exact regression fixtures; no performance measurement."""
from random import Random
from itertools import product, combinations
from functools import reduce
from math import floor
import json

rng=Random(583584)

def rank_mod(A,p):
    A=[list(map(lambda x:x%p,r)) for r in A]
    if not A:return 0
    m,n=len(A),len(A[0])
    r=0
    for j in range(n):
        k=next((k for k in range(r,m) if A[k][j]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        t=pow(A[r][j],-1,p)
        A[r]=[t*x%p for x in A[r]]
        for k in range(r+1,m):
            t=A[k][j]
            if t:A[k]=[(x-t*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==m:break
    return r

def exact_formal():
    p=101; total=0; row_crops=0; rectangles=0
    for I,J,K in product(range(1,7),repeat=3):
        A=[[pow(i+k+31,-1,p) for k in range(K)] for i in range(I)]
        B=[[pow(k+j+43,-1,p) for j in range(J)] for k in range(K)]
        for trial in range(24):
            O={(i,j) for i in range(I) for j in range(J) if rng.random()<.54}
            if not O:continue
            R=[{k for k in range(K) if rng.random()<.52} for i in range(I)]
            C=[{k for k in range(K) if rng.random()<.52} for j in range(J)]
            ri=[sum((i,j) in O for j in range(J)) for i in range(I)]
            cj=[sum((i,j) in O for i in range(I)) for j in range(J)]
            rA=rB=0
            for i in range(I):
                M=[[B[k][j] for k in range(K) if k not in R[i]] for j in range(J) if (i,j) in O]
                rr=rank_mod(M,p)
                assert rr==min(ri[i],K-len(R[i]))
                rA+=rr; row_crops+=1
            for j in range(J):
                M=[[A[i][k] for k in range(K) if k not in C[j]] for i in range(I) if (i,j) in O]
                rr=rank_mod(M,p)
                assert rr==min(cj[j],K-len(C[j]))
                rB+=rr; row_crops+=1
            S=max(1,rA,rB); L=2*S
            assert sum(min(ri[i],K) for i in range(I) if 2*len(R[i])<K)<=L
            assert sum(min(cj[j],K) for j in range(J) if 2*len(C[j])<K)<=L
            rows={i for i in range(I) if 2*len(R[i])>=K or ri[i]>=K}
            cols={j for j in range(J) if 2*len(C[j])>=K or cj[j]>=K}
            assert len(O)-sum(i in rows and j in cols for i,j in O)<=2*L
            qA=sum(map(len,R));qB=sum(map(len,C))
            assert K*len(rows)<=2*qA+L
            assert K*len(cols)<=2*qB+L
            if len(O)>=4*L:
                assert 8*(qA+L)*(qB+L)>=K*K*len(O)
                rectangles+=1
            total+=1
    return dict(epochs=total,ranked_derivative_crops=row_crops,large_epoch_rectangles=rectangles)

def xor_dot(x,y):
    return (x&y).bit_count()&1

def subspace(b):
    ans=[0]
    for v in b: ans=ans+[a^v for a in ans]
    return set(ans)

def affine_projection_replay():
    tests=0; cosets=0
    for n in range(2,8):
        N=1<<n
        for trial in range(16):
            b=[]; E={0}
            for _ in range(rng.randrange(1,n+1)):
                v=rng.randrange(1,N)
                if v in E:continue
                b.append(v);E=subspace(b)
            if not b:continue
            x0=rng.randrange(N)
            solutions=[x for x in range(N) if all(xor_dot(x^x0,row)==0 for row in b)]
            cap=rng.randrange(n+1); U=[x for x in range(N) if x.bit_count()<=cap]
            for a,b0 in product(U,repeat=2):
                direct=sum(1-2*xor_dot(a^b0,x) for x in solutions)
                want=(N//len(E))*(1-2*xor_dot(a^b0,x0)) if a^b0 in E else 0
                assert direct==want
                tests+=1
            reps={}
            for a in U:
                rep=min(a^e for e in E)
                reps[rep]=reps.get(rep,0)+1
            # One coset rank-one block, scaled integer Fourier numerator:
            # matrix square = coset size times scalar sign matrix.
            for rep,cnt in reps.items():
                els=[a for a in U if min(a^z for z in E)==rep]
                assert len(els)==cnt
                for a in els:
                    z=sum((1-2*xor_dot(a^k,x0))*(1-2*xor_dot(k^els[0],x0)) for k in els)
                    assert z==cnt*(1-2*xor_dot(a^els[0],x0))
                cosets+=1
    return dict(projector_coefficients=tests,rank_one_blocks=cosets)

def binary_simplex(dim,K):
    words=[]
    for a in range(1<<dim):
        z=0
        for j in range(K):
            c=j%((1<<dim)-1)+1
            z|=xor_dot(a,c)<<j
        words.append(z)
    assert len(set(words))==len(words)
    return words

def convolve_light(arr, weights, cap):
    nxt=[0]*(cap+1)
    for w in weights:
        if w>cap:continue
        for a,val in enumerate(arr[:cap+1-w]):
            if val:nxt[a+w]+=val
    return nxt

def entropy_cosets():
    counts=0; nontrivial=0; examined_rows=0
    for trial in range(120):
        r=rng.randrange(30,151)
        K=21
        dims=[rng.randrange(1,4) for _ in range(r)]
        codes={t:binary_simplex(t,K) for t in (1,2,3)}
        D=min(w.bit_count() for c in codes.values() for w in c if w)
        weights=[]
        for t in dims:
            shift=0
            if rng.randrange(8)==0:shift=1<<rng.randrange(K)
            a=[(shift^w).bit_count() for w in codes[t]]
            assert sum(2*w<D for w in a)<=1
            weights.append(a)
        realcap=rng.randrange(1,60)+sum(any(w==1 for w in a) for a in weights)
        pref=[[1]+[0]*realcap]
        for w in weights:pref.append(convolve_light(pref[-1],w,realcap))
        suff=[None]*(r+1);suff[r]=pref[0][:]
        for j in range(r-1,-1,-1):suff[j]=convolve_light(suff[j+1],weights[j],realcap)
        cnt=sum(pref[r])
        if not cnt:continue
        T=sum(dims)
        assert cnt<=1<<T
        L=T-(cnt.bit_length()-1)+1
        # exact condition cnt>2^(T-L)
        assert cnt*(1<<L)>1<<T
        bad=[]
        sum_heavy=0
        for j,wts in enumerate(weights):
            cum=list(suff[j+1])
            for i in range(1,len(cum)):cum[i]+=cum[i-1]
            heavy=0;num=0
            for w in wts:
                mass=sum(v*cum[realcap-w-a] for a,v in enumerate(pref[j][:max(0,realcap-w+1)]))
                num+=mass
                if 2*w>=D:heavy+=mass
            assert num==cnt
            sum_heavy+=heavy
            if 16*heavy>cnt:bad.append(j)
            examined_rows+=1
        assert D*sum_heavy<=2*realcap*cnt
        assert D*len(bad)<=32*realcap
        assert sum(t for j,t in enumerate(dims) if j not in bad)<2*L
        if 32*realcap<D*r:nontrivial+=1
        counts+=1
    return dict(affine_cosets=counts,row_marginals=examined_rows,nontrivial_row_bound=nontrivial)

def tile_replay():
    tests=0; queries=0; scalar_products=0
    for I,J,K in product(range(1,6),repeat=3):
        A=[[rng.randrange(-3,4) for k in range(K)] for i in range(I)]
        B=[[rng.randrange(-3,4) for j in range(J)] for k in range(K)]
        ref=[[sum(A[i][k]*B[k][j] for k in range(K)) for j in range(J)] for i in range(I)]
        for ir in range(1,I+1):
            for jc in range(1,J+1):
                out={};qa=qb=0
                for x in range(0,I,ir):
                    for y in range(0,J,jc):
                        ii=range(x,min(x+ir,I));jj=range(y,min(y+jc,J))
                        C={(i,j):0 for i in ii for j in jj}
                        for k in range(K):
                            ap=[A[i][k] for i in ii];bp=[B[k][j] for j in jj]
                            qa+=len(ap);qb+=len(bp)
                            for a,i in enumerate(ii):
                                for b,j in enumerate(jj):
                                    C[i,j]+=ap[a]*bp[b]
                                    scalar_products+=1
                        assert not (out.keys() & C.keys())
                        out.update(C)
                assert qa==I*K*((J+jc-1)//jc)
                assert qb==K*J*((I+ir-1)//ir)
                assert all(out[i,j]==ref[i][j] for i in range(I) for j in range(J))
                tests+=1;queries+=qa+qb
        for step in range(1,I+1):
            out={};qa=qb=0
            for x in range(0,I,step):
                ii=range(x,min(x+step,I))
                ap=[A[i][:] for i in ii];qa+=len(ii)*K
                for j in range(J):
                    z=[0]*len(ii)
                    for k in range(K):
                        b=B[k][j];qb+=1
                        for a,i in enumerate(ii):
                            z[a]+=ap[a][k]*b;scalar_products+=1
                    for a,i in enumerate(ii):out[i,j]=z[a]
            assert qa==I*K and qb==K*J*((I+step-1)//step)
            assert all(out[i,j]==ref[i][j] for i in range(I) for j in range(J))
            tests+=1;queries+=qa+qb
    return dict(tile_schedules=tests,query_events=queries,exact_native_scalar_products=scalar_products)

if __name__=="__main__":
    print(json.dumps(dict(formal=exact_formal(),fourier=affine_projection_replay(),
             entropy=entropy_cosets(),upper=tile_replay()),indent=2))

