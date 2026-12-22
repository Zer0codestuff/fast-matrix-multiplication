"""Global single-stage linear-surgery necessary constraints with exact tangent-rank audit."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,math,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1272_one_axis_per_slot_exact_linear_surgery import load
P=m.P
def columns(S):
    U=[];W=(36*36,36,1)
    for i,F in enumerate(S):
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            D={W[a]*j+W[b]*k:u*v for j,u in F[a].items()for k,v in F[b].items()}
            U.extend({W[h]*j+k:v for k,v in D.items()}for j in range(36))
    return U
def ratmod(a,p):
    m0=math.isqrt(p//2);x0,x1=p,a;y0,y1=0,1
    while abs(x1)>m0:
        q=x0//x1;x0,x1=x1,x0-q*x1;y0,y1=y1,y0-q*y1
    if y1 and abs(y1)<=m0 and math.gcd(y1,x1)==1 and (a*y1-x1)%p==0:return Q(x1,y1)
    return Q(a if a<p//2 else a-p)
def residual(C,R):
    B={}
    for i,q in R.items():m.add(B,C[i],q)
    return B
def check_slot(S,K,mod=None):
    cols=[[]for _ in S]
    for k,R in enumerate(K):
        Z=co.defaultdict(dict)
        for j,c in R.items():Z[j//108][j%108]=c
        for i,V in Z.items():cols[i].append(V)
    R=[]
    for i,F in enumerate(S):
        D=[{j:Q(q)for j,q in B.items()}for B in cols[i]]
        p0=len(dependencies(D,mod)[0])
        for h in range(3):
            U={36*h+j:v for j,v in F[h].items()}
            if len(dependencies(D+[U],mod)[0])==p0:R.append((i,h))
    return R
def main():
    H=[]
    for source in sys.argv[1:] or ('A1236/selected-two-pole-154-exact-seed.json',):
        S=load(source);m.brent(S);C=columns(S)
        piv,K=dependencies(C,P)
        V=[{j:ratmod(v,P)for j,v in z.items()}for z in K]
        A=[z for z in V if not residual(C,z)]
        print(source,'J rank modular',len(piv),'null',len(K),'rational lifts',len(A),flush=True)
        if len(A)<len(K):
            p2,R2=dependencies(C)
            assert all(not residual(C,z)for z in R2)
            A=R2;assert len(p2)>=len(piv)
            print('rational fallback rank',len(p2),'nullity',len(A),flush=True)
        T={}
        for i,F in enumerate(S):
            for h in range(3):
                for j in range(36):
                    V=F.copy();V[h]={j:Q(1)};T[108*i+36*h+j]=m.trace(V)
        drift=set()
        for V in A:
            R=co.defaultdict(Q)
            for i,c in V.items():R[i//108]+=c*T[i]
            drift.update(i for i,v in R.items() if v)
        print('trace-drift slots',sorted(drift),flush=True)
        B=check_slot(S,A,None)
        H.append(dict(source=source,variables=len(C),modular_rank=len(piv),rational_kernel=len(A),delete_slots=B,trace_drift=sorted(drift),
                      kernel=[[[j,str(v)]for j,v in L.items()]for L in A]))
        print('rational orientation candidates',B,flush=True)
    with Path('FMM-A1292-portfolio-new-seed-jacobians-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
