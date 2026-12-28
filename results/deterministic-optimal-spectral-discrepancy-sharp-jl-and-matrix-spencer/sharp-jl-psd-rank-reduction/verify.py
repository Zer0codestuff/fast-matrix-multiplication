from fractions import Fraction as Q
import itertools as I,random,json,math
from collections import Counter
cnt=Counter()
def ck(k,v):
    assert v,k
    cnt[k]+=1
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y,t=1):return [a+t*b for a,b in zip(x,y)]
def scale(a,t):return [t*x for x in a]
def orth(V):
    R=[]
    for a in V:
        b=list(a)
        for q in R:b=add(b,q,-dot(b,q)/dot(q,q))
        if any(b):R.append(b)
    return R
def tr(A):return list(zip(*A))
def mm(A,B):return [[dot(a,b) for b in tr(B)] for a in A]
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def sub(A,B):return [[a-b for a,b in zip(x,y)] for x,y in zip(A,B)]
def plus(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def frob(A,B):return sum(dot(x,y) for x,y in zip(A,B))
def norm(A):return frob(A,A)
rng=random.Random(582)
# Work in coordinate representation with exact metric by flattening symmetric matrices.
for k in [3,4,5,6]:
    coords=[(i,j) for i in range(k) for j in range(i,k)]
    bank=[]
    for i,j in coords:
        E=[[Q(0)]*k for _ in range(k)];E[i][j]=E[j][i]=Q(1)
        bank.append(sum(E,[]))
    for _ in range(25):
        tests=[]
        for _ in range(5):
            v=[Q(rng.randrange(-3,4),8*k) for _ in range(k)]
            A=[a*b for a in v for b in v]
            ck("test_frobenius_norm",dot(A,A)<=1);tests.append(A)
        q=[Q(0)]*(k*k)
        for i in range(k):q[i*k+i]=Q(rng.randrange(-2,3),5)
        weights=[Q(rng.randrange(1,10)) for _ in tests]
        g=[sum(w*A[i] for w,A in zip(weights,tests)) for i in range(k*k)]
        constraints=orth([q,g]+tests[:2])
        V=[]
        for v in bank:
            w=list(v)
            for c in constraints:w=add(w,c,-dot(w,c)/dot(c,c))
            V.append(w)
        Hs=orth(V)
        if not Hs:continue
        ratios=[sum(w*dot(A,h)**2 for w,A in zip(weights,tests))/dot(h,h) for h in Hs]
        ck("literal_bessel_hessian_trace",sum(ratios)<=sum(weights))
        h=Hs[min(range(len(Hs)),key=ratios.__getitem__)]
        ck("deterministic_min_ratio",min(ratios)<=sum(weights)/len(Hs))
        for c in [q,g]+tests[:2]:ck("literal_perpendicular_constraint",dot(c,h)==0)
        t=Q(1,100)
        ck("exact_energy_rise",dot(add(q,h,t),add(q,h,t))-dot(q,q)==t*t*dot(h,h))
# Actual rational Givens, approximate snap physically in rotated coordinate system.
for p in [Q(i,31) for i in range(-15,16)]:
    c=(1-p*p)/(1+p*p);s=2*p/(1+p*p)
    U=[[Q(1),0,0],[0,c,-s],[0,s,c]]
    ck("literal_rational_rotation",mm(tr(U),U)==eye(3))
    for e in [Q(1,10),Q(1,100),Q(1,1000)]:
        C=[[Q(1),0,0],[0,1-e,e/10],[0,e/10,Q(-1,4)]]
        C1=mm(mm(U,C),tr(U))
        ck("old_eigenvector_invariant",C1[0]==[1,0,0] and C1[1][0]==C1[2][0]==0)
        snap=[[Q(1),0,0],[0,Q(1),0],[0,0,Q(-1,4)]]
        S=mm(mm(U,snap),tr(U));ck("actual_snap_distance",norm(sub(S,C1))==norm(sub(snap,C))<=2*e*e)
        # sign removes exactly two known eigenvectors; actual factor from remaining block 1+1/4
        P=sub(eye(3),S);q=tr(U)[2]
        ck("literal_exact_frozen_kernel",mm(P,[[U[i][j] for j in [0,1]] for i in range(3)])==[[0,0],[0,0],[0,0]])
        ck("literal_rank_one_retained",P==[[Q(5,4)*u*v for v in q] for u in q])
        for a in [[1,2,3],[2,-1,0],[0,0,1]]:
            B=[[Q(x*y) for y in a] for x in a]
            factor=[Q(9,8)*x for x in q]
            G=[[x*y for y in factor] for x in factor]
            ck("actual_psd_trace_recovery",abs(frob(B,G)-frob(B,P))<=Q(1,64)*sum(x*x for x in a))
# constants with exact rational/integer arithmetic (avoid evaluating transcendentals)
for k,m in I.product([8,16,31,64,1000,10**6],[1,17,100,10**6,10**15]):
    L=1
    while 2**L<Q(3)+Q(m,k*k):L+=1
    a=math.isqrt(k*L);a+=a*a<k*L
    b=Q(1000*a,k);N=100*k*a*a+2*m+2*k+10;eta=Q(1,10**8*N*(a+1)*(k+1))
    ck("integer_log_budget",2**L>=Q(3)+Q(m,k*k))
    ck("dimension_guard",Q(9*k*k,32)-Q(k*k,16)-2>=Q(k*k,8))
    ck("rounding_drift_guard",(N+2)*eta<=b/100)
    ck("fixed_step_budget",4*(k+1)*a*a+m+k<N)
    ck("cosh_count_exponent_guard",Q(2*3*m,2**(870*L))<Q(k*k,16))
print(json.dumps({"checks":sum(cnt.values()),"counts":dict(sorted(cnt.items()))},sort_keys=True,indent=2))
