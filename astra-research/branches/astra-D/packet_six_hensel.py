"""One-more-digit test for six-packet 5-dirty candidate profiles (2,1,1,1,1)."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
from collections import Counter
import contextlib,io,json,sys,math
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import projective,echelon,is1
A=Path('../astra-A').resolve();sys.path.insert(0,str(A))
from fmm_a26_integral_smith_basis import smith
from fmm_a34_force_smith_contact import complete_unit,invint
case=[65,117,147,306,287,270]
F=Path('../astra-A/FMM-A36-target-first-scheme.json');_,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
Q0=[];Qlift=[]
for ax,n in enumerate([49,63,63]):
    V=[dict(T[j][1][ax]) for j in case]
    s,B,C=smith([[v.get(i,0) for v in V] for i in range(n)])
    data=[[s[i]*c[j] for i,c in enumerate(C)] for j in range(len(V))]
    M=invint(complete_unit(data[0],0))
    Q0.append([tuple(sum(a*b for a,b in zip(u,v)) for u in M) for v in data])
d=[len(q[0]) for q in Q0];assert d==[4,5,4]
Z=list(product(*(range(n) for n in d)))
pos={a:i for i,a in enumerate(Z)}
top=(0,)*len(d);assert tuple(q[0][0] for q in Q0)==(1,1,1) and not any(sum(q[0][1:]) for q in Q0)
K=tuple(sum(int(9*T[j][0])*Q0[0][i][a[0]]*Q0[1][i][a[1]]*Q0[2][i][a[2]] for i,j in enumerate(case)) for a in Z)
assert all((v-int(a==top))%3==0 for a,v in zip(Z,K))
R=[(v-int(a==top))//3%3 for a,v in zip(Z,K)]
def tensor(A,B,C):return tuple(A[a]*B[b]*C[c] for a,b,c in Z)
def lin(V,s,mod=None):
    R=tuple(sum(a*b for a,b in zip(s,col) if a) for col in zip(*V))
    return R if mod is None else tuple(x%mod for x in R)
def denormalize(t,N):
    x=next(i for i,v in enumerate(t) if v);i,j=divmod(x,N)
    p=t[x];U=tuple(t[k*N+j] for k in range(len(t)//N));V=tuple(t[i*N+k]*p%3 for k in range(N))
    return U,V
def span_basis(T):
    r={}
    for t in T:
        v=qt(t,r)
        if any(v):
            i=next(i for i,n in enumerate(v) if n);a=v[i]
            r[i]=tuple(a*x%3 for x in v)
    return r
def qt(t,r):
    v=[n%3 for n in t]
    for i,w in r.items():
        a=v[i]
        if a:v=[(x-a*y)%3 for x,y in zip(v,w)]
    return v
def coordinates(v,B):
    r={}
    for i,b in enumerate(B):
        x=list(b);u=[int(i==k) for k in range(len(B))]
        for j,(y,w) in r.items():
            a=x[j]
            if a:x=[(q-a*p)%3 for q,p in zip(x,y)];u=[(q-a*p)%3 for q,p in zip(u,w)]
        k=next(j for j,v in enumerate(x) if v);a=x[k]
        r[k]=(tuple(a*y%3 for y in x),tuple(a*y%3 for y in u))
    x=list(v);u=[0]*len(B)
    for j,(t,w) in r.items():
        a=x[j]
        if a:x=[(q-a*p)%3 for q,p in zip(x,t)];u=[(q+a*p)%3 for q,p in zip(u,w)]
    assert not any(x)
    return u
def basisvec(n,j):return tuple(int(i==j) for i in range(n))
EG=[tuple(basisvec(n,j) for j in range(n)) for n in d]
def tangent(abc):
    A,B,C=abc
    return [tensor(a,B,C) for a in EG[0]]+[tensor(A,b,C) for b in EG[1]]+[tensor(A,B,c) for c in EG[2]]
def degree2(F,Basis):
    # F contains quotient for mod9 carry. Factor a leading order-1 numerator in every B-image direction.
    U=[coordinates(y,Basis) for y in F]
    parts=[]
    for j,b in enumerate(Basis):
        c,a=denormalize(b,d[0])
        parts.append((a,tuple(z[j] for z in U),c))
    uplift=[list(EG[j][0]) for j in range(3)]
    for t in Z:
        if sum(x!=0 for x in t)>1:continue
        z=(F[t[1]][d[0]*t[2]+t[0]]-R[pos[t]])%3
        j=next((k for k,q in enumerate(t) if q),0)
        uplift[j][t[j]]-=3*z
    B0=tensor(*uplift)
    X0=lin([B0]+[tensor(*z) for z in parts],[1]+[3]*4)
    V=[v-q for v,q in zip(K,X0)]
    assert all(v%9==0 for v in V)
    Q=span_basis(tangent([e[0] for e in EG])+[u for f in parts for u in tangent(f)])
    L=qt((v//9 for v in V),Q)
    if not any(L):return None,True,len(Q),parts
    keep=[j for j in range(len(L)) if j not in Q]
    L=[L[j] for j in keep]
    for a,c in product(projective(d[0]),projective(d[2])):
        VV=[qt(tensor(a,b,c),Q) for b in EG[1]]
        WW=[[v[k] for k in keep] for v in VV]
        Y=span_basis(WW)
        if not any(qt(L,Y)):return (a,c),True,len(Q),parts
    return None,False,len(Q),parts
def fill(N=17):
    F=[[R[pos[(a,b,c)]] for c in range(d[2]) for a in range(d[0])] for b in range(d[1])]
    free=[j for j in range(d[0]*d[2]) if (j%d[0]==0 or j//d[0]==0)]
    lock=[j for j in range(d[0]*d[2]) if j not in free]
    tests=Counter();witness=[]
    for z in product(range(3),repeat=d[1]-1):
        for f,v in zip(F[1:],z):f[0]=v
        Q=echelon(F[1:])
        if len(Q)==4:
            rr=(r for z in product(range(3),repeat=4) if all((r:=lin(Q,z,3))[k]==F[0][k] for k in lock))
        else:
            assert len(Q)==3
            def rs():
                for xs in product(range(3),repeat=len(free)):
                    r=F[0][:]
                    for j,v in zip(free,xs):r[j]=v
                    yield tuple(r)
            rr=rs()
        for r in rr:
            tests['B_rank_cap']+=1
            X=echelon([r,*F[1:]])
            if len(X)<4:tests['rank_lt4']+=1;continue
            R1=[u for p in projective(4) if is1(u:=lin(X,p,3),d[2],d[0])]
            if len(echelon(R1))<4:continue
            tests['rank4_possible']+=1
            for b in combinations(R1,4):
                if len(echelon(b))!=4:continue
                ans,go,k,parts=degree2([r,*F[1:]],b)
                tests[f'carry_pass_{go}']+=1
                if go:
                    witness.append(dict(row0=r,bottom=z,quotient_clean_a_c=ans,parts=parts,tangent_rank=k))
                    print('mod27 feasible',witness[-1],flush=True)
                    if len(witness)>=N:return tests,witness
    return tests,witness
if __name__=='__main__':
    O,W=fill();print(O,flush=True)
    Path('packet_six_hensel_result.json').write_text(json.dumps(dict(sha=h,packet=case,dims=d,tests=O,witnesses=W),indent=2)+'\n')
