"""Exact unit elimination in Laurent coordinate rings: finite pair-dependence loci."""
from pathlib import Path
import collections as co,itertools as it,math,json,sys
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1253_balanced_six_trace_newton import at_center,encode,decode,MODS
S=MODS[6]
def mul(A,B):
    C=co.defaultdict(Q)
    for i,a in A.items():
        for j,b in B.items():C[i+j]+=a*b
    return {i:a for i,a in C.items()if a}
def sub(A,B):
    C=A.copy()
    for i,b in B.items():
        v=C.get(i,0)-b
        if v:C[i]=v
        else:C.pop(i,None)
    return C
def normalize(A):
    if not A:return A
    g=math.gcd(*(a.numerator for a in A.values()))
    d=math.lcm(*(a.denominator for a in A.values()))
    if (v:=Q(g,d))!=1:return {e:a/v for e,a in A.items()}
    return A
def polyunit(T,mode):
    if not T:return False
    if mode!='ord':return len(T)==1
    # (1-s)^a(1+s)^b unit criterion via root stripping, only no pole at s=0 is required.
    D={decode(k):v for k,v in T.items()}
    E={tuple(e[:6]+e[7:]) for e in D}
    if len(E)!=1:return False
    a={e[6]:v for e,v in D.items()};K=max(a)
    if min(a)!=0:return False
    if not K:return True
    b=[a.get(j,0)for j in range(K+1)]
    for p in (1,-1):
        while len(b)>1 and sum(v*p**j for j,v in enumerate(b))==0:
            L=[0]*(len(b)-1)
            for i in range(len(b)-1)[::-1]:L[i]=b[i+1]+(p*L[i+1] if i+1<len(L)else 0)
            b=L
    return len(b)==1
def prepare(mode,h):
    ctr={'ord':None,'zero':0,'one':1}[mode]
    T=at_center(m.TAPE,ctr)
    if mode!='ord':
        X=[]
        for W in T:
            R=[]
            for U in W:
                lo=min(e[6]for L in U.values()for e,c in L)
                R.append({k:{encode((*e[:6],0,*e[7:])):v for e,v in L if e[6]==lo}for k,L in U.items()})
            X.append([{k:d for k,d in V.items()if d}for V in R])
    else:X=[[{k:{encode(e):c for e,c in L}for k,L in U.items()}for U in W]for W in T]
    a,b=(h+1)%3,(h+2)%3
    return {i:{36*j+k:mul(U,V)for j,U in W[a].items()for k,V in W[b].items()}for i,W in enumerate(X)}
def row_degree(A):
    deg=co.defaultdict(set)
    for j,C in A.items():
        for i in C:deg[i].add(j)
    return deg
def update(col,a,pivotr,pivotc):
    b=col[pivotr]
    return {i:x for i in set(col)|set(pivotc) if i!=pivotr
            if (x:=sub(mul(a,col.get(i,{})),mul(b,pivotc.get(i,{}))))}
def run(mode,h,style=0):
    A=prepare(mode,h);D=row_degree(A);steps=[]
    for q in range(153):
        sel=None;key=None
        for j,C in A.items():
            n=len(C)
            for i,p in C.items():
                dr=len(D[i])
                key1=((n-1)*(dr-1),len(p), n if not style else dr,i,j)
                if (key is None or key1<key)and polyunit(p,mode):sel=(i,j,p);key=key1
        if not sel:break
        i,j,a=sel
        C=A.pop(j);T=D[i].copy()-{j}
        for k in C:D[k].remove(j)
        for k in T:
            L=A[k]
            B=update(L,a,i,C)
            for s in L.keys()-B.keys():D[s].remove(k)
            for s in B.keys()-L.keys():D[s].add(k)
            if B:
                # A global scalar monomial is a unit. Strip it in Laurent unit exponents
                # without shifting t54 (which is noninvertible on the ord chart).
                mr=min(B);mk=min(B[mr]);e=list(decode(mk));e[6]=0
                u=encode(e)
                if u:B={s:{d-u:v for d,v in P.items()}for s,P in B.items()}
            A[k]=B
        steps.append([i,j,[[list(decode(e)),str(v)]for e,v in sorted(a.items())]])
        if sum(len(Y)for C in A.values()for Y in C.values())>140000:
            print('size guard',mode,h,q+1,flush=True);break
    print(mode,h,'removed',len(steps),'remaining',len(A),'active rows',sum(bool(X)for X in D.values()),
        'remaining monomials',sum(len(Y)for C in A.values()for Y in C.values()),flush=True)
    return dict(steps=steps,remaining={j:{i:[[list(decode(e)),str(v)]for e,v in sorted(P.items())]for i,P in C.items()}for j,C in A.items()})
def main():
    H={}
    for mode in ('zero','one','ord'):
        H[mode]={}
        for h in range(3):H[mode][h]=run(mode,h)
    with Path('FMM-A1260-finite-portal-pairspan-unit-elimination-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
