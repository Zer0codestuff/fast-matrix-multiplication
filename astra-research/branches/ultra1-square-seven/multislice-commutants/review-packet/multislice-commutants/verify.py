#!/usr/bin/env python3
"""Independent exact Laurent replay and commutant dimension checks."""
from collections import Counter
from fractions import Fraction
from itertools import product,combinations
from pathlib import Path
import json

H=Path(__file__).resolve().parent

def matmul(A,B):
    return [[sum(a*b for a,b in zip(u,v)) for v in zip(*B)] for u in A]

def rref(A,p=None):
    if not A:return [],[]
    F=[list(map(Fraction,u)) for u in A] if p is None else [[v%p for v in u] for u in A]
    n=len(F);m=len(F[0]);k=0;I=[]
    def mod(a):return a if p is None else a%p
    for j in range(m):
        l=next((i for i in range(k,n) if F[i][j]),None)
        if l is None:continue
        F[k],F[l]=F[l],F[k];a=F[k][j]
        a=1/a if p is None else pow(a,-1,p)
        F[k]=[mod(a*v) for v in F[k]]
        for i in range(n):
            if i!=k and F[i][j]:
                a=F[i][j];F[i]=[mod(x-a*y) for x,y in zip(F[i],F[k])]
        I.append(j);k+=1
        if k==n:break
    return F[:k],I

def kernel(A):
    U,I=rref(A);N=len(A[0])
    return [[int(i==j) if i not in I else -U[I.index(i)][j] for i in range(N)] for j in range(N) if j not in I]

def rank(A,p=None):
    # Sparse row elimination independent of the RREF implementation.
    if not A:return 0
    E={}
    for raw in A:
        Q={i:Fraction(v) for i,v in enumerate(raw) if v} if p is None else {i:v%p for i,v in enumerate(raw) if v%p}
        while Q:
            j=min(Q);v=Q[j]
            if j not in E:
                w=1/v if p is None else pow(v,-1,p)
                E[j]={i:u*w if p is None else u*w%p for i,u in Q.items()}
                break
            for i,a in E[j].items():
                n=Q.get(i,0)-v*a
                if p is not None:n%=p
                if n:Q[i]=n
                else:Q.pop(i,None)
    return len(E)

def commutant(G,p=None):
    n=len(G[0]);C=[]
    for A in G:
        for i,j in product(range(n),repeat=2):
            R=[0]*(n*n)
            for k in range(n):
                R[i*n+k]+=A[k][j]
                R[k*n+j]-=A[i][k]
            C.append(R)
    return n*n-rank(C,p)

def pow_x(f,k):
    d=len(f)-1;G=[0]*(max(k,d-1)+1);G[k]=1
    for i in range(len(G)-1,d-1,-1):
        for j,c in enumerate(f[:-1]):G[i-d+j]-=G[i]*c
    return G[:d]

def independent_table(name):
    if name=='dual':
        return [[[int(a+b==c) for c in range(2)] for b in range(2)] for a in range(2)]
    ids=[(0,0),(0,1),(1,1)] if name=='upper-triangular' else list(product(range(2),repeat=2))
    E=[[[int((i,j)==P) for j in range(2)] for i in range(2)] for P in ids]
    return [[[matmul(A,B)[i][j] for i,j in ids] for B in E] for A in E]

def native_expected(z):
    s=z['s']; h=z['free_block_count'];meta=z['metadata'];C={};ms=0
    for i,j,k in product(range(s),range(s),range(2)):
        C[k*s+i,k*s+j,i*s+j]=1
    if meta['kind']=='commutant-algebra':
        T=independent_table(meta['name'])
        assert T==meta['table'] and h==2
        n=len(T)
        k1,k2=meta['kernel_directions']
        A=z['old_left']; B=z['old_right']
        assert A==B and all(t[-1]==0 for t in (k1,k2))
        for C0 in (k1,k2):
            assert all(sum(a[i]*b[j]*t for a,b,t in zip(A,B,C0))==0 for i,j in product(range(2),repeat=2))
        assert k1[4]==1 and k2[4]==0 and 24*16-55*7==-1
        for ell in (2,3,5,7,11,101):
            assert any(a[0]%ell and a[1]%ell for a in A[2:])
            assert rank([k1,k2],ell)==2
            assert commutant(meta['generators'],ell)==n
        assert [commutant(meta['generators']),n]==[n,n]
        for k,r,i,j in product(range(h),range(n),range(n),range(n)):
            x=T[j][i][r]
            if x:C[2*s+k*s+r,2*s+k*s+j,s*s+i]=x
        ms=n
    elif meta['kind']=='clock-hybrid':
        d,p,g,r=(meta[k] for k in ('d','p','good_dimension','remainder'))
        f=meta['polynomial']; assert g==d*p and s==g+r
        for i,j,t,k,c in product(range(p),range(p),range(d),range(2),range(d)):
            V=pow_x(f,t+c)
            for l,x in enumerate(V):
                if x:C[2*s+k*g+i*d+l,2*s+k*g+j*d+c,s*s+(i*p+j)*d+t]=x
        ms=p*p*d+1
        for i in range(2*r-2):
            k=2*s+2*g+i
            C[k,k,s*s+ms-1]=1
    elif meta['kind']=='clock-menu':
        assert h==2
        offset=0
        for p,n in meta['shapes']:
            assert n%(2*meta['d'])==0; b=n//2
            for i,j,k,c in product(range(p),range(p),range(2),range(b)):
                C[2*s+k*s+offset+i*b+c,2*s+k*s+offset+j*b+c,s*s+ms+i*p+j]=1
            offset+=p*b;ms+=p*p
        assert offset==s
    else:
        d=meta['d'];p=meta['p'];f=meta['polynomial']
        assert s==d*p and h==2
        whole=meta['kind']=='clock-centralizer'
        times,d0=(d,d) if whole else (1,1)
        for i,j,t,k,c in product(range(p),range(p),range(times),range(h),range(d)):
            V=pow_x(f,t+c)
            for l,x in enumerate(V):
                if x:C[2*s+k*s+i*d+l,2*s+k*s+j*d+c,s*s+(i*p+j)*d0+t]=x
        # Independently build the repeated companion matrix from the powers
        # of its scalar polynomial generator.
        U=[[pow_x(f,j+1)[i] for j in range(d)] for i in range(d)]
        Y=[[U[i%d][j%d] if i//d==j//d else 0 for j in range(s)] for i in range(s)]
        assert commutant([Y])==p*p*d
        ms=p*p*d0
    return C,ms

def blockmat(L,R,c):
    return tuple(sum(L[2*i+k]*R[2*k+j] for k in range(2))%c for i,j in product(range(2),repeat=2))
def badd(A,B,c):return tuple((a+b)%c for a,b in zip(A,B))
def bscale(A,t,c):return tuple(a*t%c for a in A)

def noncommute(z,C,p):
    dim=z['dims']
    U=[tuple((i*(j+5)+j*j+1)%p for j in range(4)) for i in range(dim[0])]
    V=[tuple((3+i*i+(j+3)*i+4*j*j)%p for j in range(4)) for i in range(dim[1])]
    Z=(0,0,0,0);got={};want={}
    def enc(A,T):
        out={}
        for i,d,z in A:out[d]=badd(out.get(d,Z),bscale(T[i],z,p),p)
        return out
    for A,B,W in z['gates']:
        for ((a,u),(b,v),(i,c,w)) in product(enc(A,U).items(),enc(B,V).items(),W):
            if a+b+c<=0:
                K=a+b+c,i;got[K]=badd(got.get(K,Z),bscale(blockmat(u,v,p),w,p),p)
    assert not any(any(v) for (a,i),v in got.items() if a<0)
    for (i,j,k),w in C.items():want[k]=badd(want.get(k,Z),bscale(blockmat(U[i],V[j],p),w,p),p)
    assert all(got.get((0,k),Z)==want.get(k,Z) for k in range(dim[2]))

def tape(p):
    z=json.loads(p.read_text());C,ms=native_expected(z);s=z['s'];h=z['free_block_count'];dim=z['dims']
    w=2*s-2 if z['metadata']['kind']=='clock-hybrid' else h*s
    assert dim==[2*s+w,2*s+w,s*s+ms] and z['scalar_terms']==len(z['gates'])==z['old_gates']*s*s
    assert all(any(A) for A in z['old_left']) and all(any(B) for B in z['old_right']) and all(z['old_output'])
    for W in (z['old_left'],z['old_right']):
        assert all(u[0]*v[1]!=u[1]*v[0] for u,v in combinations(W,2))
    R=Counter();N=0
    for G in z['gates']:
        for h,A in enumerate(G):assert A and all(0<=i<dim[h] and v for i,k,v in A)
        for ((i,a,u),(j,b,v),(k,c,w)) in product(*G):
            R[(a+b+c,i,j,k)] +=u*v*w;N+=1
    assert not any(v for (d,i,j,k),v in R.items() if d<0)
    if z['metadata'].get('nonconstant_old_scalar_chart'):
        assert any(e==1 and i<2*s for g in z['gates'] for i,e,v in g[0])
        assert any(e==1 and i<2*s for g in z['gates'] for i,e,v in g[1])
        assert not any(v for (d,i,j,k),v in R.items() if d>0 and i<2*s and j<2*s and k<s*s)
    assert {(i,j,k):v for (d,i,j,k),v in R.items() if d==0 and v}==C
    for m in (2,4,7):noncommute(z,C,m)
    return dict(file=p.name,dimensions=dim,exact_leading_coefficients=dim[0]*dim[1]*dim[2],
                Laurent_monomial_contributions=N,extra_output_slices=ms,ordered_block_replays=3)

def main():
    F=sorted(p for p in H.glob('*.json') if p.name.startswith(('clock','universal')))
    D=[tape(p) for p in F]; assert len(D)==10
    summary=dict(tapes=len(D),all_exact_leading_coefficients=sum(v['exact_leading_coefficients'] for v in D),
      ordered_block_replays=sum(v['ordered_block_replays'] for v in D),negative_leakage=0)
    (H/'independent-audit.json').write_text(json.dumps(dict(summary=summary,tapes=D),separators=(',',':'))+'\n')
    print(summary,flush=True)
if __name__=='__main__':main()
