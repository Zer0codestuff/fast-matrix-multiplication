"""Exact selectors, block-difference identities, and lower-bound arithmetic."""
from strassen import U,V,W,D,matrix
from itertools import product
from math import isqrt,ceil
from fractions import Fraction as F
import random,json
DUALS=(((1,1),(0,1)),((1,1),(1,0)))   # Within actual left outer rows, factors f and g families
SEL=((2,5),(3,6))                   # P3/P6 and P4/P7, zero-based
def unroll(bits):return sum(x<<(len(bits)-1-i) for i,x in enumerate(bits))
def entries(P):
    return [ [(j//2,j%2,x) for j,x in enumerate(v) if x] for v in P]
def tensor_aggregate(h,coeff):
    n=2**h;M=[[0]*(n*n) for _ in range(n*n)]
    u=entries(U);v=entries(V)
    def term_coords(banks):
        return [(unroll([r[0] for r in p])*n+unroll([r[1] for r in p]),sumprod(r[2] for r in p)) for p in product(*banks)]
    for word,x in coeff.items():
        for i,z in term_coords([u[j] for j in word]):
            for k,y in term_coords([v[j] for j in word]):M[i][k]+=x*z*y
    return M
def sumprod(it):
    v=1
    for z in it:v*=z
    return v
def cube(h):return list(product((0,1),repeat=h))
def comp(t):return tuple(1-x for x in t)
def cr(i,j,n):return unroll(i)*n+unroll(j)
def verify_edge(h):
    B=cube(h);n=1<<h;kd=list(product(range(7),repeat=h))
    rr=random.Random(826124+h)
    coeff0={s:sumprod([7,-4,9,3,2,6,1][i] for i in s) for s in kd}
    Mtarget=tensor_aggregate(h,coeff0)
    # Exact rank-n benchmark and explicit block equality.
    aa={z:sumprod(1+(2-1)*j for j in z) for z in B};bb={z:sumprod(1+(3-1)*j for j in z) for z in B}
    for i,b,d,k in product(B,repeat=4):
        assert Mtarget[cr(i,b,n)][cr(d,k,n)]==(aa[i]*bb[k] if b==d else 0)
    coeff0[kd[0]]+=1237
    coeff0[(0,)+(5,)*(h-1)]-=3571
    ref=tensor_aggregate(h,coeff0)
    coeff={s:rr.randint(-9,9) for s in kd};M=tensor_aggregate(h,coeff)
    count=0;bad=0;ratiochecks=0
    for beta in B:
        for d in range(h):
            if beta[d]:continue
            gamma=beta[:d]+(1,)+beta[d+1:]
            i=cr(comp(beta),beta,n);f=cr(beta,comp(beta),n)
            outer=comp(beta);z=outer[:d]+(0,)+outer[d+1:];e=cr(beta,z,n)
            assert ref[i][f]
            den=ref[i][f];num=ref[i][e]
            for t in B:
                row=cr(comp(t),t,n)
                assert den*ref[row][e]==num*ref[row][f]
                ratiochecks+=1
            rvec=[den*m[e]-num*m[f] for m in M]
            wvec=[den*m[e]-num*m[f] for m in ref]
            bad+=any(wvec)
            for outside in B:
                if outside not in (beta,gamma):
                    assert all(rvec[cr(i,outside,n)]==0 for i in B)
            for k in B:
                if k[d]:continue
                P=tuple(SEL[b][i] for b,i in zip(beta,k))
                j0=P[:d]+(2,)+P[d+1:];j1=P[:d]+(3,)+P[d+1:]
                def dual(b):
                    return sum(rvec[cr(i,b,n)]*sumprod(DUALS[t][j][u] for t,j,u in zip(b,k,i)) for i in B)
                assert dual(beta)-dual(gamma)==den*coeff[j1]-num*coeff[j0]
                count+=1
    return dict(n=n,block_equalities=n**4,local_edge_rows=count,anchor_kernel_checks=ratiochecks,example_dirty_edges=bad)
def base_field(p):
    rows=0;opt=0
    for x in product(range(1,p),repeat=7):
        a=matrix(x);rows+=1
        q3=pow(x[5],-1,p);q4=pow(x[6],-1,p)
        rank2=all((a[i][j]-a[i][1]*q3*a[2][j]-a[i][2]*q4*a[1][j])%p==0 for i,j in product(range(4),repeat=2))
        A=[[a[2*i][j] for j in range(2)] for i in range(2)];B=[[a[2*i+1][j+2] for j in range(2)] for i in range(2)]
        form=all((A[i][j]-B[i][j])%p==0 for i,j in product(range(2),repeat=2)) and all(a[2*i+s][2*t+j]%p==0 for i,j,s,t in product(range(2),repeat=4) if s!=t)
        form=form and (A[0][0]*A[1][1]-A[0][1]*A[1][0])%p==0
        assert rank2==form
        opt+=rank2
    return dict(p=p,full_support_cases=rows,rank_two_cases=opt)
def optimal_clean_lower(h):
    a=9*(2**h)**2;b=1024*h;q=isqrt(a//b)
    return 2**h+q+int(q*q*b<a)
def cube_replay():
    out={}
    for h in range(1,5):
        n=1<<h;Q=32768;r=[isqrt(k*Q*Q) for k in range(h+1)]
        for a in range(1<<n):
            q=0
            for v in range(n):
                if not (a>>v&1):q+=r[sum((a>>(v^(1<<j)))&1 for j in range(h))]
            k=a.bit_count()
            assert q*n>=Q*k*(n-k),(h,a,q)
        out[h]=1<<n
    return out
if __name__=='__main__':
    data=dict(tensorized_checks=[verify_edge(h) for h in (1,2,3,4)],base_rank_two_classification=[base_field(p) for p in (2,3,5)],exact_conservative_cube_bound_checks=cube_replay(),adaptive_lower_check_examples=[dict(n=2**h,unconditional_extra=2**h+ceil(F(3*2**h,368*h)),optimal_clean_extra=optimal_clean_lower(h)) for h in (4,7,10,12,16,20,24)])
    print(json.dumps(data,indent=2))
