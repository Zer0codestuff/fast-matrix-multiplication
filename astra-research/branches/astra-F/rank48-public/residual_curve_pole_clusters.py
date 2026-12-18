#!/usr/bin/env python3
"""Laurent-limit decompositions of complete verified rational residual curves."""
from residual_curve_local_surgery import *
from residual_rationalize_algebraic_curve import polynomial_shift,expand
from fractions import Fraction as F
def laur(a,b,t):
    if a==zero:return {}
    if t is None:
        z=len(b)-len(a);a=list(reversed(a));b=list(reversed(b))
    else:
        a=polynomial_shift(a,t);b=polynomial_shift(b,t);z=0
        while not a[0]:a=a[1:];z+=1
        while not b[0]:b=b[1:];z-=1
    if z>0:return {}
    w=expand(a,b,-z)
    return {i+z:x for i,x in enumerate(w) if x}
def series(c,t):
    Q=[]
    for i in range(16):
        out={}
        for a,b,c0 in itertools.product(range(8),repeat=3):
            P=[c[24*i+8*m+j] for m,j in enumerate((a,b,c0))]
            if any(r==zero for r,s in P):continue
            A=polyprod(P[0][0],polyprod(P[1][0],P[2][0]))
            B=polyprod(P[0][1],polyprod(P[1][1],P[2][1]))
            for k,x in laur(A,B,t).items():out.setdefault(k,{})[64*a+8*b+c0]=x/4
        Q.append(out)
    return Q
def spanr(A,m):
    C=[{} for i in range(8)]
    for k,u in A.items():
        I=(k//64,(k//8)%8,k%8);j,l=[I[i] for i in range(3) if i!=m]
        C[I[m]][8*j+l]=u
    return len(elim(C)[0])
def splits(Q):
    H=defaultdict(list);N=[];P=[]
    for i,A in enumerate(Q):
        L=min(A,default=3)
        if L>=0:
            N.append(i)
        else:
            LT=A[L];a=LT[min(LT)]
            H[(L,tuple(sorted((k,x/a) for k,x in LT.items())))].append(i)
            P.append(i)
    G=[];pairs=[]
    for I in H.values():
        J={}
        for i in I:
            for n,A in Q[i].items():add(J.setdefault(n,{}),A,F(1))
        remaining=[n for n,A in J.items() if A and n<0]
        if remaining:G.append({'ids':I,'remaining_poles':remaining});continue
        A=J.get(0,{})
        r=[spanr(A,m) for m in range(3)]
        g={'ids':I,'constant_support':len(A),'den':lcm(*(x.denominator for x in A.values())),'flattenings':r}
        G.append(g);pairs.append(g)
    return P,N,G,pairs
def main(name,path):
    D0,T,V=load(name)
    R=json.loads(path.read_text())
    C=[(list(map(F,a)),list(map(F,b))) for a,b in R['pade']]
    poles=set().union(*(rational_roots(B) for _,B in C));out=[]
    for t in sorted(poles)+[None]:
        S=series(C,t);P,N,G,C0=splits(S)
        E={}
        for A in S:
            for i,B in A.items():add(E.setdefault(i,{}),B,F(1))
        assert not any(v for k,v in E.items() if k<0)
        assert all(E[0].get(i,0)==v for i,v in enumerate(D0['residual']))
        if P:
            ej={'param':str(t),'nonfinite_product_ids':P,'finite_product_ids':N,'clusters':G}
            print(ej,flush=True);out.append(ej)
        else:
            print(t,'removable factor poles, all products finite',flush=True)
    (path.with_name(path.stem+'_pole_clusters.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]))
