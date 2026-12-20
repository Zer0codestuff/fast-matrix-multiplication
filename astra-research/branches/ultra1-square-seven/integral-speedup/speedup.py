#!/usr/bin/env python3
"""Concrete degree certificates for integral one-slice speedups."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,json,time,random
import sympy as sp
from sympy.polys.fields import field
H=Path(__file__).resolve().parent
P=H.parent/'packet-compiler'
J=H.parent/'jet-cover'
K,t=field('t',sp.QQ)

def src(label):
    files={
      '3':P/'laurent-verified-smirnov333-20-182-approx.json',
      '4':P/'laurent-verified-smirnov444-46-352-approx.json',
      '5':P/'laurent-verified-smirnov555-90-710-approx.json',
      '6':J/'verified-rectangular-composed-6-cube-border140.json',
      '233':H.parent/'secondary-grade'/'adaptive-Laurent-smirnov233-14-108-approx-joint-r14.json',
      '322':P/'laurent-verified-bini223-10-52-approx.json',
      'strassen':P/'laurent-verified-strassen.json'}
    if label=='strassen':
        W=[({0:1,3:1},{0:1,3:1},{0:1,3:1}),
           ({2:1,3:1},{0:1},{1:1,3:-1}),
           ({0:1},{1:1,3:-1},{2:1,3:1}),
           ({3:1},{2:1,0:-1},{0:1,1:1}),
           ({0:1,1:1},{3:1},{0:-1,2:1}),
           ({2:1,0:-1},{0:1,1:1},{3:1}),
           ({1:1,3:-1},{2:1,3:1},{0:1})]
        return [4]*3,[[{i:K(v)for i,v in V.items()}for V in S]for S in W],{(2*i+j,2*j+k,2*k+i):1 for i,j,k in product(range(2),repeat=3)}
    if label.startswith('cw'):
        q=int(label[2:]);D=[q+1]*3
        W=[[{0:K.one,i:t},{0:K.one,i:t},{0:t**-2,i:t**-1}]for i in range(1,q+1)]
        W.append([{0:K.one,**{i:t*t for i in range(1,q+1)}},{0:K.one,**{i:t*t for i in range(1,q+1)}},{0:-t**-3,**{i:-t**-1 for i in range(1,q+1)}}])
        W.append([{0:K.one},{0:K.one},{0:t**-3-q*t**-2}])
        target={I:1 for i in range(1,q+1) for I in [(0,i,i),(i,0,i),(i,i,0)]}
        return D,W,target
    path=files[label]
    z=json.loads(path.read_text());d=z.get('shape',z.get('meta',{}).get('shape'))
    W=[[{int(i):sum((K(sp.Rational(v))*t**int(k)for k,v in Q.items()),K.zero)for i,Q in T.items()}for T in U]for U in z['terms']]
    if label=='322':d=d[2:]+d[:2];W=[U[2:]+U[:2]for U in W]
    D=[d[k]*d[(k+1)%3]for k in range(3)]
    target={(i*d[1]+j,j*d[2]+k,k*d[0]+i):1 for i,j,k in product(*(range(v) for v in d))}
    return D,W,target

def nz(A):return {i:v for i,v in A.items()if v}
def val(a):return min(k[0]for k in a.numer)-min(k[0]for k in a.denom)
def unit(a):return a and integral_lead(a) in (1,-1)
def integral_lead(a):
    ix=min(a.numer);iy=min(a.denom)
    return a.numer[ix]/a.denom[iy]
def transpose(A):return [list(r)for r in zip(*A)]
def mul(A,B):
    C=transpose(B)
    return [[sum((p*q for p,q in zip(X,Y)if p and q),K.zero)for Y in C]for X in A]
def eye(n):return [[K(int(i==j))for j in range(n)]for i in range(n)]

def invert(A):
    d=len(A);T=[u+v for u,v in zip(A,eye(d))];det=K.one
    for j in range(d):
        avail=[i for i in range(j,d) if T[i][j]]
        if not avail:return None,K.zero
        v=min(avail,key=lambda k:(len(T[k][j].numer)+len(T[k][j].denom),val(T[k][j])))
        if j!=v:T[j],T[v]=T[v],T[j];det=-det
        p=T[j][j];det*=p;T[j]=[u/p for u in T[j]]
        for k in range(d):
            if k!=j and T[k][j]:
                q=T[k][j];T[k]=[u-q*v for u,v in zip(T[k],T[j])]
    return [u[d:]for u in T],det

def eval_mod(f,a,p):
    def at(P):return sum(int(c.numerator)*pow(int(c.denominator),-1,p)*pow(a,k[0],p) for k,c in P.items())%p
    return at(f.numer)*pow(at(f.denom),-1,p)%p if f else 0
def basis_mod(cols,order,p):
    T=[];I=[]
    for j in order:
        Q=list(cols[j])
        for k,X in T:
            if Q[k]:
                b=Q[k];Q=[(u-b*v)%p for u,v in zip(Q,X)]
        if any(Q):
            k=next(i for i,v in enumerate(Q)if v)
            b=pow(Q[k],-1,p);T.append((k,[v*b%p for v in Q]));I.append(j)
    return I
def inverse_basis(A,seed=1,limit=140):
    d=len(A);r=len(A[0]);rr=random.Random(seed);seen=set();p=65521
    cols=transpose(A)
    initial=[]
    for col in cols:
        q=min((val(u)for u in col if u),default=0)
        initial.append([0 if not u or val(u)>q else int(integral_lead(u))%p for u in col])
    for step in range(limit):
        keys=list(range(r))
        if step:rr.shuffle(keys)
        if step%5==4:
            a=2+step;V=[[eval_mod(u,a,p)for u in col]for col in cols]
        else:
            V=initial
        I=tuple(sorted(basis_mod(V,keys,p)))
        if len(I)!=d or I in seen:continue
        seen.add(I)
        inv,det=invert([[col[j]for j in I]for col in A])
        if unit(det):return I,inv,det
    raise RuntimeError(f'no unit determinant in {len(seen)} selected bases')

def jet(f,hi):
    if not f:return {}
    low=val(f)
    if low>hi:return {}
    n=min(f.numer)[0];m=min(f.denom)[0];b=f.denom[(m,)]
    A={i[0]-n:c/b for i,c in f.numer.items()};B={i[0]-m:c/b for i,c in f.denom.items() if i[0]>m}
    C={}
    for q in range(hi-low+1):
        a=A.get(q,0)-sum(b*C.get(q-j,0)for j,b in B.items()if j<=q)
        if a:
            assert a.denominator==1,(str(f),q,a)
            C[q]=int(a)
    return {i+low:v for i,v in C.items()}

def verify(W,shape,target):
    # Each retained coefficient is truncated only after bounding the other two valuations.
    P=Counter();triples=0;slots=[]
    for T in W:
        mins=[min((val(v)for v in A.values()if v),default=10**20)for A in T]
        if sum(mins)>0:
            slots.append([{} for _ in range(3)]);continue
        L=[{i:jet(v,-sum(mins[j]for j in range(3)if j!=k))for i,v in A.items()} for k,A in enumerate(T)]
        L=[{i:v for i,v in A.items()if v}for A in L];slots.append(L)
        for (i,A),(j,B),(k,C) in product(*(S.items()for S in L)):
            for (p,a),(q,b),(r,c) in product(A.items(),B.items(),C.items()):
                if p+q+r<=0:
                    P[p+q+r,i,j,k]+=a*b*c;triples+=1
    V={I:v for I,v in P.items()if v}
    assert not any(I[0]<0 for I in V),'negative Laurent error'
    assert {I[1:]:v for I,v in V.items()}==target,(len(V),len(target))
    assert all(0<=i<d for I in target for i,d in zip(I,shape))
    return slots,triples

def complete_equal(D,W,T,order,label):
    W=[tuple(S[i]for i in order)for S in W];D=[D[i]for i in order];T={tuple(I[i]for i in order):v for I,v in T.items()}
    a,b,c=D;r=len(W);assert a<=b
    A=[[U[0].get(i,K.zero)for U in W]for i in range(a)]
    B=[[U[1].get(i,K.zero)for U in W]for i in range(b)]
    I,V,det=inverse_basis(A);assert mul(V,[[row[i]for i in I]for row in A])==eye(a)
    # Pay b packed products, with B_aug=I_b, A_aug=A*B^T. This is most
    # useful for squares. A pivot remains valid even when a!=b.
    U=[j for j in range(r)if j not in I];d=len(U)
    L=mul(V,[[row[j]for j in U]for row in A])
    M=mul(A,transpose(B))
    k0=3*max(1,max(-val(v)for S in W for Q in S for v in Q.values()if v),max((-val(v)for P0 in L for v in P0 if v),default=0))+2
    z=t**k0;zz=z**-2;out=[]
    ij={i:p for p,i in enumerate(I)};uj={j:p for p,j in enumerate(U)}
    for j,(A0,B0,C0) in enumerate(W):
        A1={**A0}
        if j in uj:A1[a+uj[j]]=z
        B1={**B0}
        if j in uj:B1[b+uj[j]]=z
        else:B1.update({b+k:-z*L[ij[j]][k]for k in range(d)if L[ij[j]][k]})
        out.append([A1,B1,{**C0,c:zz}])
    for j in range(b):
        A0={i:M[i][j]for i in range(a)if M[i][j]}
        A0.update({a+k:z*B[j][u]for k,u in enumerate(U)if B[j][u]})
        out.append([A0,{j:K.one},{c:-zz}])
    shape=[a+d,b+d,c+1];target={**T,**{(a+i,b+i,c):1 for i in range(d)}}
    C,triples=verify(out,shape,target)
    outp=dict(source=label,orientation=order,source_shape=D,source_slots=r,paid_slice=b,recovered_slice=d,actual_dimensions=shape,slots=r+b,all_leading_equations=shape[0]*shape[1]*shape[2],coefficient_contributions=triples,pivot=list(I),pivot_det=str(det),terms=C,target=[[i,j,k,w]for (i,j,k),w in sorted(target.items())])
    path=H/f'speedup-{label}-{"".join(map(str,order))}.json';path.write_text(json.dumps(outp,separators=(',',':'))+'\n')
    print({k:v for k,v in outp.items()if k not in ('terms','target')},flush=True)
    return outp

def main():
    for label in sys.argv[1:]:
        D,W,T=src(label)
        print('source',label,'dimensions',D,'slots',len(W),flush=True)
        for order in [(0,1,2),(1,2,0),(2,0,1)]:
            if D[order[0]]<=D[order[1]]:complete_equal(D,W,T,order,label)
if __name__=='__main__':main()
