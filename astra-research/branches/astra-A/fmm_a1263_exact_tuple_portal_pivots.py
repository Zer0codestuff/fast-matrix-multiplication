"""Tuple-exponent exact elimination with explicit unit stripping; no packed-exponent overflow."""
from pathlib import Path
import collections as co,itertools as it,math,json,sys
from fractions import Fraction as Q
from fmm_a1251_verify_newton_certificates_independent import expanded
ZERO=(0,)*12
def expadd(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(A,B):
    C=co.defaultdict(Q)
    for i,a in A.items():
        for j,b in B.items():C[expadd(i,j)]+=a*b
    return {i:a for i,a in C.items()if a}
def add(A,B,c=1):
    for k,b in B.items():
        v=A.get(k,0)+c*b
        if v:A[k]=v
        else:A.pop(k,None)
def sub(A,B):
    C=A.copy();add(C,B,-1);return C
def bisectp(P):
    K=co.defaultdict(dict)
    for e,v in P.items():K[e[:6]+e[7:]][e[6]]=v
    return K
def dq(A,k):
    lo=min(A);hi=max(A)
    if lo==hi:return None
    V={};c=Q(0)
    for j in range(hi,lo,-1):
        c=A.get(j,0)+k*c
        if c:V[j-1]=c
    return V if A.get(lo,0)+k*c==0 else None
def unit(T,mode):
    if not T:return False
    if mode in ('zero','one'):return len(T)==1
    Z=bisectp(T)
    if len(Z)!=1:return False
    a=next(iter(Z.values()))
    if mode=='ord' and min(a):return False
    for z in (-1,1):
        while b:=dq(a,z):a=b
    return len(a)==1 and (mode=='ordnz' or not min(a))
def normalize(C,mode):
    if not C:return C,[None,0,0]
    e0=list(min(C[min(C)]));e0[6]=min(e[6]for P in C.values()for e in P)if mode=='ordnz' else 0
    S={i:{tuple(x-y for x,y in zip(e,e0)):v for e,v in P.items()}for i,P in C.items()}
    ct=[]
    for z in (-1,1):
        n=0
        if mode not in ('zero','one'):
            W={i:bisectp(P)for i,P in S.items()}
            while True:
                A={}
                for i,L in W.items():
                    B={}
                    for e,T in L.items():
                        U=dq(T,z)
                        if U is None:break
                        B[e]=U
                    if len(B)!=len(L):break
                    A[i]=B
                if len(A)!=len(W):break
                W=A;n+=1
            if n:
                S={i:{(*e[:6],t,*e[6:]):v for e,P in L.items()for t,v in P.items()}for i,L in W.items()}
        ct.append(n)
    content=Q(math.gcd(*(v.numerator for U in S.values()for v in U.values())),
              math.lcm(*(v.denominator for U in S.values()for v in U.values())))
    if content!=1:S={i:{e:v/content for e,v in U.items()}for i,U in S.items()}
    return S,[e0,*ct,str(content)]
def local(center):
    O=expanded(center);B=[[co.defaultdict(dict)for _ in range(3)]for _ in range(153)]
    for (i,h,k,e),c in O.items():B[i][h][k][e]=c
    if center is None:return B
    R=[]
    for F in B:
        Z=[]
        for U in F:
            w=min(e[6]for P in U.values()for e in P)
            V={k:{(*e[:6],0,*e[7:]):c for e,c in P.items()if e[6]==w}for k,P in U.items()}
            Z.append({k:P for k,P in V.items()if P})
        R.append(Z)
    return R
def matrixproduct(A,B):
    H=co.defaultdict(dict)
    for (a,U),(b,V)in it.product(A.items(),B.items()):
        if a%6==b//6:add(H[6*(a//6)+b%6],mul(U,V))
    return {k:P for k,P in H.items()if P}
def prep(mode,h,datatype):
    B=local({'ord':None,'ordnz':None,'zero':0,'one':1}[mode])
    if datatype=='pair':
        return {i:{36*j+k:mul(U,V)for j,U in F[(h+1)%3].items()for k,V in F[(h+2)%3].items()}for i,F in enumerate(B)}
    A={i:matrixproduct(matrixproduct(F[h],F[(h+1)%3]),F[(h+2)%3])for i,F in enumerate(B)}
    A[153]={7*i:{ZERO:Q(1)}for i in range(6)}
    return {i:P for i,P in A.items()if P}
def run(mode,h,datatype,style=0):
    A=prep(mode,h,datatype)
    A={j:normalize(C,mode)[0]for j,C in A.items()}
    D=co.defaultdict(set)
    for j,C in A.items():
        for i in C:D[i].add(j)
    L=[]
    for u in range(len(A) if datatype=='pair' else 36):
        opt=None;k0=None
        for j,C in A.items():
            n=len(C)
            for i,p in C.items():
                dr=len(D[i])
                key=((n-1)*(dr-1),len(p),n if not style else dr,i,j)
                if (k0 is None or key<k0)and unit(p,mode):k0=key;opt=i,j,p
        if not opt:break
        i,j,a=opt;C=A.pop(j);T=D[i].copy()-{j}
        for k in C:D[k].remove(j)
        for k in T:
            V=A[k];b=V[i]
            B={l:P for l in V.keys()|C.keys() if l!=i if (P:=sub(mul(a,V.get(l,{})),mul(b,C.get(l,{}))))}
            for l in V.keys()-B.keys():D[l].remove(k)
            for l in B.keys()-V.keys():D[l].add(k)
            A[k]=normalize(B,mode)[0]
        L.append([i,j,[[e,str(v)]for e,v in sorted(a.items())]])
        if sum(len(P)for C in A.values()for P in C.values())>75000:print('size guard active');break
    print(mode,datatype,h,len(L),'remaining cols',len(A),'active',sum(bool(X)for X in D.values()),
          'residual monomials',sum(len(P)for C in A.values()for P in C.values()),flush=True)
    return dict(pivots=L,residual=[[j,[[i,[[e,str(v)]for e,v in sorted(P.items())]]for i,P in C.items()]]for j,C in A.items()if C])
def main():
    H=[]
    for mode in ('zero','one','ord','ordnz'):
      for dtype in ('pair','order')if mode!='ordnz'else ('pair',):
        for h in range(3):H.append(dict(mode=mode,datatype=dtype,axis=h,data=run(mode,h,dtype)))
    with Path('FMM-A1263-exact-tuple-portal-symbolic-pivots-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
