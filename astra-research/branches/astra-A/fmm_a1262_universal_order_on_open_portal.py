"""Universal physical order at the finite removable centers, exact Laurent units."""
import itertools as it,collections as co,json
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1253_balanced_six_trace_newton import at_center,encode,decode
from fmm_a1260_finite_portal_pairspan_unit_elimination import mul,sub,row_degree,update,polyunit
def sum_P(A,B):
    for k,c in B.items():
        w=A.get(k,0)+c
        if w:A[k]=w
        else:A.pop(k,None)
def cyc(A,B,C):
    Y=co.defaultdict(dict)
    for (a,U),(b,V),(c,W) in it.product(A.items(),B.items(),C.items()):
        if a%6==b//6 and b%6==c//6:
            sum_P(Y[6*(a//6)+c%6],mul(mul(U,V),W))
    return {i:p for i,p in Y.items()if p}
def prepare(center,h):
    T=at_center(m.TAPE,center);R=[]
    for F in T:
        D=[]
        for U in F:
            lo=min(e[6]for L in U.values()for e,c in L)
            P={k:{encode((*e[:6],0,*e[7:])):v for e,v in L if e[6]==lo}for k,L in U.items()}
            D.append({k:W for k,W in P.items()if W})
        R.append(D)
    L={i:cyc(*(F[(h+j)%3]for j in range(3)))for i,F in enumerate(R)}
    L[153]={7*i:{0:Q(1)}for i in range(6)}
    return {i:F for i,F in L.items()if F}
def run(center,h):
    A=prepare(center,h);D=row_degree(A);steps=[]
    for q in range(36):
        vals=(((len(D[i])-1)*(len(C)-1),len(C),i,j)for j,C in A.items()for i,p in C.items()if polyunit(p,'ord'))
        z=min(vals,default=None)
        if z is None:break
        _,_,i,j=z;p=A[j][i];C=A.pop(j);T=D[i].copy()-{j}
        for k in C:D[k].remove(j)
        for k in T:
            L=A[k];B=update(L,p,i,C)
            for s in L.keys()-B.keys():D[s].remove(k)
            for s in B.keys()-L.keys():D[s].add(k)
            if B:
                mk0=list(decode(min(B[min(B)])));mk0[6]=0;mk=encode(mk0);B={s:{d-mk:v for d,v in P.items()}for s,P in B.items()}
            A[k]=B
        steps.append([i,j,[[list(decode(e)),str(v)]for e,v in p.items()]])
    print(center,h,len(steps),'active rows',sum(bool(X)for X in D.values()),flush=True)
    return dict(steps=steps,remaining={j:{i:[[list(decode(e)),str(v)]for e,v in sorted(P.items())]for i,P in C.items()}for j,C in A.items()if C})
def main():
    H={}
    for c in (None,):
        H[c]={h:run(c,h)for h in range(3)}
    with Path('FMM-A1262-universal-order-ordinary-portal-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
