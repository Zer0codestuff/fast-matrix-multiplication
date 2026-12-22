"""When balanced closed matrices span the whole physical order at each vertex."""
from fractions import Fraction as Q
import itertools as it,json,collections as co
from pathlib import Path
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import lseries
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def mm(A,B):
    D=co.defaultdict(Q)
    for k,c in A.items():
        for j in range(6):
            v=B.get(6*(k%6)+j,0)
            if v:D[k//6*6+j]+=c*v
    return {i:c for i,c in D.items()if c}
def cycles(S,h):
    return [mm(mm(F[h],F[(h+1)%3]),F[(h+2)%3])for F in S]
def algebra_basis(S,h):
    D=cycles(S,h)
    U=list(D)
    P0=len(dependencies(U,m.P)[0])
    S0=[[[i],U[i]] for i in range(len(U))]
    def insert(P,V):
        z={k:m.pm(v)for k,v in V.items()if m.pm(v)}
        while z:
            k=min(z);v=z[k]
            if k not in P:
                r=pow(v,-1,m.P);P[k]={j:c*r%m.P for j,c in z.items()};return True
            for j,c in P[k].items():
                a=(z.get(j,0)-v*c)%m.P
                if a:z[j]=a
                else:z.pop(j,None)
        return False
    P={};L=[]
    Id={7*i:Q(1)for i in range(6)}
    if insert(P,Id):L.append(([],Id))
    for w,V in S0:
        if insert(P,V):L.append((tuple(w),V))
    j=1
    while j<len(L) and len(P)<36:
        w,V=L[j];j+=1
        for i,W in enumerate(D):
            Z=mm(V,W)
            if Z and insert(P,Z):L.append(((*w,i),Z))
        if len(P)==36:break
    return P0,L
def main():
    S0=m.evaluation(m.A['base'])
    T=lseries([(Q(1),0)for _ in range(12)],(1,Q(1),1),emin=-16,emax=9)
    S1=[[E[min(E)]for E in V]for V in T if sum(map(min,V))==0]
    assert len(S1)==153
    m.brent(S1)
    H={}
    for i,S in enumerate((S0,S1)):
        L=[]
        for h in range(3):
            p,V=algebra_basis(S,h)
            print(i,h,'cycle span',p,'algebra span',len(V),'max word',max(len(w)for w,W in V),flush=True)
            L.append([[list(w),[[k,str(c)]for k,c in W.items()]]for w,W in V])
        H[str(i)]=L
    with Path('FMM-A1255-balanced-physical-order-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
