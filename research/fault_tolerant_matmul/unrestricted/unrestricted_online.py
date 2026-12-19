"""Exact physical replays of unrestricted skinny-product coding and adaptive feedback."""
from fractions import Fraction as F
from itertools import combinations
import random,json
Z=(0,)*4
class Field:
    def __init__(self,p=0):self.p=p
    def sc(self,x):return x%self.p if self.p else F(x)
    def div(self,x,y):return self.sc(x*pow(int(y),-1,self.p)) if self.p else F(x)/F(y)
    def block(self,x):return tuple(self.sc(v) for v in x)
    def lin(self,cs,xs):
        cs=list(cs);xs=list(xs)
        return self.block(sum(c*x[z] for c,x in zip(cs,xs)) for z in range(4))
    def mul(self,a,b):
        x,y,z,w=a;e,f,g,h=b
        return self.block([x*e+y*g,x*f+y*h,z*e+w*g,z*f+w*h])
def matrix(r,m,k,p,A,B):
    return [r.lin([1]*k,[r.mul(A[i*k+j],B[j*p+l]) for j in range(k)]) for i in range(m) for l in range(p)]
def vector(t,D,r):
    return [int(i==D-1) for i in range(D)] if t is None else [r.sc(t**i) for i in range(D)]
def interpolate(r,selected,D):
    A=[vector(t,D,r)+list(y) for t,y in selected]
    for j in range(D):
        i=next(i for i in range(j,D) if A[i][j]);A[j],A[i]=A[i],A[j]
        v=A[j][j];A[j]=[r.div(x,v) for x in A[j]]
        for k in range(D):
            if k!=j and (v:=A[k][j]):A[k]=[r.sc(a-v*b) for a,b in zip(A[k],A[j])]
    return [tuple(x[D:]) for x in A]
def code(r,m,k,p,A,B,f,op):
    if k==1:
        lu=list(range(m));rv=[m*j for j in range(p)]
        ans=[i+m*j for i in range(m) for j in range(p)]
    elif p==1:
        lu=list(range(m*k));rv=list(reversed(range(k)))
        ans=[k*i+k-1 for i in range(m)]
    elif m==1:
        lu=list(reversed(range(k)));rv=[k*j+i for i in range(k) for j in range(p)]
        ans=[k*j+k-1 for j in range(p)]
    else:raise ValueError('skinny dimensions only')
    da=max(lu)+1;db=max(rv)+1;D=da+db-1;N=D+2*f
    if r.p and r.p+1<N:raise ValueError('not enough distinct projective evaluation nodes')
    ts=(list(range(N)) if not r.p or N<=r.p else list(range(r.p))+[None])
    def eval(t):
        u=vector(t,da,r);v=vector(t,db,r)
        return op(r.lin([u[i] for i in lu],A),r.lin([v[i] for i in rv],B))
    enc=[(t,eval(t)) for t in ts[:D+f]];P=interpolate(r,enc[:D],D)
    if not all(r.lin(vector(t,D,r),P)==y for t,y in enc):
        enc.extend((t,eval(t)) for t in ts[D+f:])
        for suspect in combinations(range(N),f):
            choose=[z for i,z in enumerate(enc) if i not in suspect][:D]
            P=interpolate(r,choose,D)
            if sum(r.lin(vector(t,D,r),P)!=y for t,y in enc)<=f:break
        else:raise AssertionError('No valid codeword')
    return [P[i] for i in ans],D+f,N
def adaptive_one(r,m,n,A,B,op):
    assert not r.p or r.p>=m+1
    old=[[op(A[n*i+j],B[j]) for i in range(m)] for j in range(n)]
    diff=[r.lin([1]*(m)+[-1],old[j]+[op(r.lin([1]*m,A[j::n]),B[j])]) for j in range(n)]
    bad=[i for i,v in enumerate(diff) if v!=Z]
    assert len(bad)<=1
    if bad:
        j=bad[0];w=list(range(1,m+1));target=op(r.lin(w,A[j::n]),B[j])
        residual=r.lin(w+[-1],old[j]+[target])
        if residual!=Z:
            i=next(i for i,z in enumerate(w) if r.lin([z],[diff[j]])==residual)
            old[j][i]=r.lin([1,-1],[old[j][i],diff[j]])
    return [r.lin([1]*n,[row[i] for row in old]) for i in range(m)]
def run_code(p,m,n,k,f):
    r=Field(p);rr=random.Random(938238+p+7*m+n);A=[r.block(rr.randrange(-5,6) for _ in range(4)) for i in range(m*n)];B=[r.block(rr.randrange(-5,6) for _ in range(4)) for i in range(n*k)]
    C=matrix(r,m,n,k,A,B);assert any(r.mul(a,b)!=r.mul(b,a) for a,b in zip(A,B))
    count=0;D=m*k if n==1 else (m+k-1)*n+n-1;N=D+2*f
    e=r.block([2,4,0,8]);g=r.block([3,5,7,9]);one=r.block([1,0,1,1])
    v=[{}, {0:e,N-1:g}, {1:e,3:g}, {0:one,N-1:g}, {2:e,N-2:one}]
    if f>2:v.append({0:one,3:e,N-1:g})
    seen=[]
    for faults in v:
        count=0
        def faulty(a,b):
            nonlocal count
            pos=count;count+=1
            return r.lin([1,1],[r.mul(a,b),faults.get(pos,Z)])
        result,d,t=code(r,m,n,k,A,B,f,faulty)
        assert result==C and d==D+f and t==N and count in (d,t)
        seen.append(count)
    assert seen[0]==D+f and N in seen
    return dict(shape=[m,n,k],prime=p,faults=f,clean=D+f,worst=N,physical_cases=seen)
def run_adaptive(p,m,n):
    r=Field(p);g=random.Random(59311+p+m+n);A=[r.block(g.randrange(p) for _ in range(4)) for j in range(m*n)];B=[r.block(g.randrange(p) for _ in range(4)) for j in range(n)]
    assert any(r.mul(a,b)!=r.mul(b,a) for a,b in zip(A,B))
    C=matrix(r,m,n,1,A,B);R=m*n;clean=R+n
    e=r.block((1,1,0,1));results=[]
    for faults in ({},{0:e},{R-1:e},{R:e},{clean-1:e}):
        counter=[0]
        def op(a,b):
            i=counter[0];counter[0]+=1
            return r.lin([1,1],[r.mul(a,b),faults.get(i,Z)])
        assert adaptive_one(r,m,n,A,B,op)==C
        results.append(counter[0])
    assert results==[clean,clean+1,clean+1,clean+1,clean+1]
    return dict(shape=[m,n,1],p=p,clean=clean,adaptive_worst=clean+1,physical_cases=results)
def lower(n,m,p):
    d=(m+1)*n;s=1
    while d*(p-1)>s*p**(s+1):s+=1
    return dict(shape=[m,n,1],p=p,minimum_fixed_lower=d+max(s,1),adaptive_opt=d+1,exact_large_field_fixed_threshold=d)
if __name__=='__main__':
    print(json.dumps(dict(projective_polynomial_probes=[run_code(0,3,4,1,2),run_code(11,2,3,1,2),run_code(0,1,7,1,3),run_code(0,3,1,4,2)],finite_adaptive=[run_adaptive(2,1,17),run_adaptive(5,3,9)],finite_fixed_inequalities=[lower(n,m,p) for n,m,p in [(64,1,2),(1024,1,2),(2**20,1,2),(64,3,5),(1024,3,5)]]),indent=2))
