"""Simultaneous rational approximation per factor, with exact ambient replay."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from flint import nmod_mat
import sys,time,json
from verify_DPS48_full_chart_rational import fg,verify,join,fits
from reconstruct_DPS48_full_tangent import get_data

def pade_group(R,a,b,p):
    n=len(R[0]);Q=[]
    for S in R:
        for i in range(a+1,n):
            u=[S[i-j]%p if i-j>=0 else 0 for j in range(1,b+1)]+[(-S[i])%p]
            if any(u):Q.append(u)
    if not b:
        if Q:return
        U=[1]
    else:
        if len(Q)<b+1:return
        C,k=nmod_mat(Q,p).rref();H=[next(i for i in range(b+1)if C[j,i])for j in range(k)]
        if b in H or k<b:return
        U=[1]+[int(C[i,b])for i in range(b)]
    S=[tuple(sum(U[q]*V[i-q]for q in range(min(i,b)+1))%p for i in range(a+1))for V in R]
    return U,S

def solve_group(R,P):
    n=min(len(S[0])for S in R)
    if all(all(not any(v[1:])for v in S)for S in R):
        z=[join([[v[0]]for v in L],P)[0]for L in zip(*R,strict=True)]
        return [((x,), (F(1),))for x in z],(0,0)
    if all(S==[S[0]]for S in R):
        Z=fits([S[0]for S in R],P);return (([Z],(len(Z[0])-1,len(Z[1])-1))if Z is not None else (None,None))
    L=sorted(((a,b)for a in range(n-1)for b in range(n-1)),key=lambda t:(sum(t),max(t),t))
    for a,b in L:
        T=[pade_group(S,a,b,p)for S,p in zip(R,P,strict=True)]
        if any(t is None for t in T):continue
        try:
            d=join([x[0]for x in T],P)
            q=[join(list(V),P)for V in zip(*(x[1]for x in T),strict=True)]
        except ArithmeticError:continue
        return [(v,d)for v in q],(a,b)
    return None,None
def run(name,deg,mode='axes'):
    name0=name+('-custom'if mode=='custom'else '')
    A=[json.loads(P.read_bytes())for P in sorted(Path('.').glob(f'DPS48-FULL-CHART-FORMAL-{name0}-p*-order{deg}-count*.json'))];p=[J['prime']for J in A];assert len(p)>=2
    F0,D=get_data(name);U=[];tm=time.monotonic()
    for i in range(min(len(J['axes'])for J in A)):
        G=[J['axes'][i]for J in A];n=min(v['orders']for v in G)+1
        if n<6:continue
        W=[]
        for S in G:
            V=[[0]*2304 for _ in range(n)]
            for j,R in enumerate(S['series'][:n]):
                for k,v in R:V[j][k]=v
            W.append(list(zip(*V,strict=True)))
        R=[];H=Counter();N=0
        for j in range(0,2304,16):
            Z,Q=solve_group([v[j:j+16]for v in W],p)
            if Z is None:
                # A complex row may still consist of individually simple rays.
                Z=[fits([v[j+k]for v in W],p)for k in range(16)]
                N+=sum(z is None for z in Z)
            else:H[Q]+=1
            R.extend(Z)
        J=dict(axis=i,tangent_coords=G[0].get('tangent_coords'),formal_order=n-1,fit_count=2304-N,pade_counts=[(k,v)for k,v in sorted(H.items())],primes=p)
        if N==0:
            K=[(fg(u),fg(v))for u,v in R];assert all(a[0]/b[0]==F0[k//768][k//16%48][k%16]for k,(a,b)in enumerate(K))
            q,E=verify(K,D);J.update(polynomial_denominator_degree=q,exact_bad_entries=len(E),first_errors=E[:10])
            if not E:J['rational_curve']=[(list(map(str,a)),list(map(str,b)))for a,b in R]
        U.append(J);Path(f'DPS48-FULL-CHART-RATIONAL-{name0}-vector-order{deg}.json').write_text(json.dumps(U,indent=2)+'\n');print({k:v if k!='rational_curve'else len(v)for k,v in J.items()},time.monotonic()-tm,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3]if len(sys.argv)>3 else 'axes')
