from collections import Counter
from itertools import product,combinations_with_replacement as cwr
from math import prod
from fractions import Fraction
from json import load,dumps
from pathlib import Path
I={k:list(cwr(range(6),k)) for k in range(6)}
ids={k:{m:i for i,m in enumerate(v)} for k,v in I.items()}
def rr(A,p):
    A=[[a%p for a in b] for b in A]
    n=len(A[0]); piv=[]; j=0
    for i in range(n):
        k=next((k for k in range(j,len(A)) if A[k][i]),None)
        if k is None:continue
        A[k],A[j]=A[j],A[k]; inv=pow(A[j][i],-1,p)
        A[j]=[w*inv%p for w in A[j]]
        for k,r in enumerate(A):
            if k!=j and r[i]:
                c=r[i];A[k]=[(x-c*y)%p for x,y in zip(r,A[j])]
        piv.append(i);j+=1
        if j==len(A):break
    return piv,A

def make(pts,weights,p):
 global F,H,D4,M5,Der0
 def mo(m):return sum(w*prod(row[i] for i in m) for w,row in zip(weights,pts))%p
 assert all(mo(m)==0 for k in range(3) for m in I[k])
 F={m:mo(m) for m in I[3]}
 H=[[f((i,)+u) for u in I[2]] for i in range(6)]
 D4=[]
 for u in I[4]:
     D4.append([sum(f(u[:j]+u[j+1:]) for j,z in enumerate(u) if z==i) for i in range(6)])
 M5=[]
 for u in I[5]:
     h=u[0]; a=D4[ids[4][tuple(sorted(list(u[1:])))]]
     for i in sorted(set(u[1:])-{h}):
         j=u.index(i);b=D4[ids[4][u[:j]+u[j+1:]]]
         r=[0]*36;r[6*h:6*h+6]=[-w for w in a];r[6*i:6*i+6]=b
         M5.append(r)
 Der0=[]
 for u in I[3]:
     r=[0]*37
     for j,b in enumerate(u):
         for a in range(6):r[6*b+a]+=f(u[:j]+(a,)+u[j+1:])
     r[-1]=-f(u);Der0.append(r)
 
def f(a):return F[tuple(sorted(a))]
def test(p):
    piv,R=rr(H,p)
    if len(piv)!=6:return [len(piv)]
    C2=[]
    for i,u in enumerate(I[2]):
        if i not in piv:
            row={u:1}
            row.update({I[2][k]:-R[j][i] for j,k in enumerate(piv) if R[j][i]})
            C2.append(row)
    M4=[]
    Dr=[]
    for A,B in cwr(C2,2):
        r=[0]*len(I[4])
        for (u,s),(v,t) in product(A.items(),B.items()):r[ids[4][tuple(sorted(u+v))]]+=s*t
        M4.append(r)
    for A in C2:
        for i in range(6):
            w=[0]*6
            for (u,v),z in A.items():
                if u==i:w[v]+=z
                if v==i:w[u]+=z
            Dr.append(w)
    return [len(rr(A,p)[0]) for A in (H,M4,D4,M5,Der0,Dr)]


pts=[[2,0,1,2,0,0],[1,0,1,0,1,0],[2,2,1,2,1,2],[2,2,0,1,1,2],[1,1,0,1,1,0],
 [2,1,2,2,1,2],[2,2,0,1,2,1],[1,0,0,0,2,2],[1,1,2,1,2,0],
 [2,1,2,2,0,2],[2,0,2,0,2,2],[1,1,0,2,2,1],[1,0,1,0,2,2],[1,1,1,2,1,0],[1,0,1,1,1,2]]
ws=[1]*9+[-1]*6
assert len(set(map(tuple,pts)))==15
make(pts,ws,3)
ans=test(3)
assert ans==[6,120,6,36,36,6]
pv,R=rr(H,3)
piv,mat=rr([[r[i] for i in pv]+[int(j==k) for k in range(6)] for j,r in enumerate(H)],3)
assert piv==list(range(6))
C2=[{I[2][v]:mat[j][6+i] for j,v in enumerate(pv)} for i in range(6)]
top=next(m for m in I[3] if F[m])
gens=[{():1}]+[{(i,):1} for i in range(6)]+C2+[{top:pow(F[top],-1,3)}]
V=[[sum(a*prod(v[i] for i in m) for m,a in g.items())%3 for v in pts] for g in gens]
ds=[0]+[1]*6+[2]*6+[3]
checks=0
for i,j,k in product(range(14),repeat=3):
    d=ds[i]+ds[j]+ds[k];s=sorted((i,j,k))
    if d>3:continue
    rhs=0
    if d==3 and s==[0,0,13]:rhs=1
    if d==3 and s[0]==0 and 1<=s[1]<=6 and 7<=s[2]<=12:rhs=int(s[2]-s[1]==6)
    if d==3 and 1<=s[0] and s[2]<=6:rhs=F[tuple(q-1 for q in s)]
    assert sum(w*a*b*c for w,a,b,c in zip(ws,V[i],V[j],V[k]))%3==rhs
    checks+=1

ternary={"prime":3,"points":pts,"weights":ws,"certificate_ranks":ans,"ordered_positions":14**3,
         "literal_non_positive_window_checks":checks,"literal_moments":28}
def mul4(a,b):
    x,y,z,w=a%2,a//2,b%2,b//2
    return ((x*z+y*w)%2)+2*((x*w+y*z+y*w)%2)
def prod4(vals):
    a=1
    for b in vals:a=mul4(a,b)
    return a
def cf(a):return mul4(a,a)
V0=[[0,1,1,1,0,1,1,1,1,0,0,0,1,0,0],
 [0,1,0,0,1,0,1,1,1,1,1,1,0,1,0],
 [0,1,0,0,1,1,1,0,1,1,0,0,1,1,1],
 [1,0,0,0,0,0,0,0,0,1,1,0,1,0,0],
 [1,0,1,0,1,1,1,1,1,0,1,0,0,1,0],
 [1,1,0,0,0,1,0,1,1,1,0,1,1,1,0]]
AP=[tuple(v[j] for v in V0) for j in range(7)];W=[1]*7
cp=[]
for i,w in enumerate((2,2,2,1)):
    a=tuple(v[7+2*i]+2*v[8+2*i] for v in V0)
    AP.extend((a,tuple(map(cf,a)))); W.extend((w,cf(w)))
    cp.append((a,w))
assert len(set(AP))==15
from functools import reduce
from operator import xor
def ff(m,a):return prod4(a[i] for i in m)
def momo(m):
    s=reduce(xor,(mul4(w,ff(m,a)) for w,a in zip(W,AP)),0)
    assert s in (0,1)
    return s
assert all(momo(u)==0 for k in range(3) for u in I[k])
def init2(F0):
    global F,H,D4,M5,Der0
    F=F0
    H=[[f((i,)+u) for u in I[2]] for i in range(6)]
    D4=[[sum(f(u[:j]+u[j+1:]) for j,z in enumerate(u) if z==i) for i in range(6)] for u in I[4]]
    M5=[]
    for u in I[5]:
        h=u[0]; a=D4[ids[4][u[1:]]]
        for i in sorted(set(u[1:])-{h}):
            j=u.index(i);b=D4[ids[4][u[:j]+u[j+1:]]]
            r=[0]*36;r[6*h:6*h+6]=[-w for w in a];r[6*i:6*i+6]=b
            M5.append(r)
    Der0=[]
    for u in I[3]:
        r=[0]*37
        for j,b in enumerate(u):
            for a in range(6):r[6*b+a]+=f(u[:j]+(a,)+u[j+1:])
        r[-1]=-f(u);Der0.append(r)
init2({u:momo(u) for u in I[3]})
A2=test(2)
assert A2==[6,120,6,36,36,6]
pv,R=rr(H,2)
piv,mat=rr([[r[i] for i in pv]+[int(j==k) for k in range(6)] for j,r in enumerate(H)],2)
assert piv==list(range(6))
C2=[{I[2][v]:mat[j][6+i] for j,v in enumerate(pv)} for i in range(6)]
top=next(m for m in I[3] if F[m])
gens=[{():1}]+[{(i,):1} for i in range(6)]+C2+[{top:1}]
def value(u,a):return reduce(xor,(mul4(c,ff(m,a)) for m,c in u.items()),0)
VV=[[value(g,v) for v in AP] for g in gens]
def kar0(x,y):
    a,b,c,d=x%2,x//2,y%2,y//2
    p0=a*c;p1=b*d;p2=(a^b)*(c^d)
    return (p0^p1)+2*(p2^p0)
def tr(a):return a//2
for i,j,k,w in product(range(4),repeat=4):
    assert kar0(i,j)==mul4(i,j)
    v=prod4((kar0(i,j),k,w))
    assert tr(v)==(v^cf(v))
checks=0
for i,j,k in product(range(14),repeat=3):
    d=ds[i]+ds[j]+ds[k];s=sorted((i,j,k))
    if d>3:continue
    rhs=0
    if d==3 and s==[0,0,13]:rhs=1
    if d==3 and s[0]==0 and 1<=s[1]<=6 and 7<=s[2]<=12:rhs=int(s[2]-s[1]==6)
    if d==3 and 1<=s[0] and s[2]<=6:rhs=F[tuple(q-1 for q in s)]
    geom=reduce(xor,(prod4((w,x,y,z)) for w,x,y,z in zip(W,VV[i],VV[j],VV[k])),0)
    base=reduce(xor,(prod4((VV[i][l],VV[j][l],VV[k][l])) for l in range(7)),0)
    base=reduce(xor,(tr(prod4((w,kar0(value(gens[i],a),value(gens[j],a)),value(gens[k],a))))
                    for a,w in cp),base)
    assert geom==base==rhs
    checks+=1
print(dumps({"ternary":ternary,"binary":{"prime":2,"geometric_cloud_slots":15,"native_Laurent_slots":19,
    "paired_vectors":V0,"points_over_F4":AP,"weights_over_F4":W,"certificate_ranks":A2,
    "literal_non_positive_window_checks":checks,"literal_moments":28,"quadratic_scalar_checks":4**4}},
    sort_keys=True,indent=2))
