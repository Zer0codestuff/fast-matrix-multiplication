from pathlib import Path
from itertools import product, permutations
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sys,json
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(B/'f310-replay'))
from check_pinned_dps_slp import sms,P,digest,BLOB,exact_macro

def load():
    U,V,W=[sms(P/f'd801-dps-public-4x4x4-accurate_{tag}.sms')for tag in 'LRP']
    return list(zip(U,V,[[z[4*j+i]for i,j in product(range(4),repeat=2)]for z in zip(*W)]))

def norm(a):return sum(x*x for x in a)
def meanW(T,S,n):return sum(S)/(n*n)
def meanPair(T,R,n):
    A=B=C=D=Q()
    for (u,v,w),r in zip(T,R):
        d=norm(u)*norm(v)
        for i,j in product(range(n),repeat=2):
            X=[[u[i*n+k]*v[l*n+j] for l in range(n)] for k in range(n)]
            A+=r*sum(X[k][k]**2 for k in range(n))/d
            B+=r*sum(X[k][k]*X[l][l] for k,l in product(range(n),repeat=2)if k!=l)/d
            C+=r*sum(X[k][l]**2 for k,l in product(range(n),repeat=2)if k!=l)/d
            D+=r*sum(X[k][l]*X[l][k] for k,l in product(range(n),repeat=2)if k!=l)/d
    A/=n**3
    B/=n**3*(n-1);C/=n**3*(n-1);D/=n**3*(n-1)
    return A+(n-1)*B,A-B,C+D,C-D

def entry_means(T,n,bal):
    H=max(norm(u)*norm(v)*max(x*x for x in w)for u,v,w in T)
    a=[Q(),Q()];b=[Q(),Q()]; largest=[]
    for t,(u,v,w) in enumerate(T):
        ua,va=norm(u),norm(v)
        for j,i in product(range(n),repeat=2):
            x=w[j*n+i]
            if not x:continue
            r=ua*va*x*x/H
            s=bal(r)
            assert r<=s<=1
            if r==1:largest.append((t,j,i))
            e=sum(u[i*n+k]**2 for k in range(n))/ua
            f=sum(v[k*n+j]**2 for k in range(n))/va
            a[0]+=s*e;a[1]+=s*(1-e)
            b[0]+=r/s*f;b[1]+=r/s*(1-f)
    return H,[a[0]/n**3,a[1]/(n**3*(n-1)),b[0]/n**3,b[1]/(n**3*(n-1))],largest

def oriented(T,pa,pb,pc,sa,sb,sc):
    n=len(pa)
    def move(z,p,q,a,b):return [z[p[i]*n+q[j]]*a[i]*b[j]for i,j in product(range(n),repeat=2)]
    return [(move(u,pa,pb,sa,sb),move(v,pb,pc,sb,sc),move(w,pc,pa,sc,sa))for u,v,w in T]
def sanity_brent(T,n):
    for i,j,k in product(range(n*n),repeat=3):
        assert sum(u[i]*v[j]*w[k]for u,v,w in T)==int(i%n==j//n and j%n==k//n and k%n==i//n)
    return n**6

def independent_pair_twirl(T,n,coeff):
    R=defaultdict(Q)
    for (u,v,_),ct in zip(T,coeff):
        if not ct: continue
        d=norm(u)*norm(v)
        terms=[(i,k,l,j,ct*u[i*n+k]*v[l*n+j]/d,u[i*n+k]*v[l*n+j],
                (1<<i)^(1<<(n+k))^(1<<(n+l))^(1<<(2*n+j)))
               for i,k,l,j in product(range(n),repeat=4)if u[i*n+k] and v[l*n+j]]
        for (i,k,l,j,v0,_,sg), (ii,kk,ll,jj,_,v1,sg2) in product(terms,repeat=2):
            if sg==sg2:
                assert (i,j)==(ii,jj)
                R[k,l,kk,ll]+=v0*v1
    S=defaultdict(Q)
    pp=list(permutations(range(n)))
    for (k,l,kk,ll),v in R.items():
        for p in pp:S[p[k],p[l],p[kk],p[ll]]+=v/(len(pp)*n*n)
    a,b,c,d=S[0,0,0,0],S[0,0,1,1],S[0,1,0,1],S[0,1,1,0]
    for k,l,kk,ll in product(range(n),repeat=4):
        if (k,l)==(kk,ll):q=a if k==l else c
        elif k==l and kk==ll:q=b
        elif k==ll and l==kk:q=d
        else:q=0
        assert S[k,l,kk,ll]==q
    return a+(n-1)*b,a-b,c+d,c-d,n**4

def independent_entry_twirl(T,n,H):
    A=[Q()]*n**2;B=[Q()]*n**2
    for u,v,w in T:
        ua,va=norm(u),norm(v)
        for i,j in product(range(n),repeat=2):
            x=w[j*n+i]
            if not x:continue
            r=ua*va*x*x/H
            s=(r+Q(1,2))/Q(3,2)
            # Enumerate physical row/column permutations taking old i,j to fixed 0,0.
            # A and B have diagonal sign character, so only squares survive.
            for p in permutations(range(n)):
                if p[0]!=i:continue
                for sh in range(n):
                    for a,k in product(range(n),repeat=2):
                        A[n*a+k]+=s*u[n*p[a]+(sh+k)%n]**2 / (ua*n**3*6)
            for q in permutations(range(n)):
                if q[0]!=j:continue
                for sh in range(n):
                    for k,b in product(range(n),repeat=2):
                        B[n*k+b]+=r/s*v[n*((sh+k)%n)+q[b]]**2 / (va*n**3*6)
    return A,B

def main():
    T=load();N=4
    f=[norm(u)*norm(v)*norm(w)for u,v,w in T]
    h=max(f);S=[q/h for q in f]
    assert h==16 and Counter(f)=={Q(8):32,Q(16):16}
    assert meanW(T,S,N)==2
    ep,ck=list(meanPair(T,[Q(1)]*48,N)),independent_pair_twirl(T,N,[Q(1)]*48)
    assert ep==list(ck[:-1])==[Q(5,16),Q(11,48),Q(3,16),Q(7,48)]
    E=lambda r:(r+Q(1,2))/Q(3,2)
    k,em,ls=entry_means(T,N,E)
    assert k==8 and em==[Q(3,4),Q(1,2),Q(31,48),Q(19,48)] and len(ls)==16
    ae,be=independent_entry_twirl(T,N,k)
    assert ae==[Q(3,4)]*4+[Q(1,2)]*12 and be==[Q(31,48),Q(19,48),Q(19,48),Q(19,48)]*4
    exact=exact_macro()
    p=tuple(range(N)); signs=(1,1,1,1)
    cases=[(p,p,p,signs,signs,signs),((0,2,1,3),(3,2,1,0),(1,3,2,0),(-1,1,-1,1),(-1,-1,1,1),(1,-1,-1,1)),
           ((3,2,1,0),(2,0,3,1),(1,3,0,2),(-1,1,1,1),(1,1,-1,1),(-1,-1,-1,-1))]
    assert 400*8192+700<2**26/4
    assert Q(24,7)**2 < 12 and (1+2400)**2 < 2**26
    print(json.dumps(dict(status='PASS',source_exact_Brent=4096,oriented_Brent=sum(sanity_brent(oriented(T,*g),N)for g in cases),
              atom_squared_frobenius=str(h),atom_squared_entry=str(k),Frobenius_atoms={str(a):b for a,b in Counter(f).items()},
              normalized_mean_W='2',normalized_mean_paired_eigenvalues=list(map(str,ep)),paired_block_coefficients_checked=ck[-1],
              normalized_mean_entry=[str(em[0]),str(em[2])],entry_coordinate_gram_diagonals_checked=len(ae)+len(be),
              worst_entry_slots=ls,source_SLP_depths=[e['depth']for e in exact]),indent=2))
if __name__=='__main__':main()
