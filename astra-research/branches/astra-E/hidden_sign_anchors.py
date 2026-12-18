"""E05 candidate: rational invariants anchoring role-preserving gauge stabilizers."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
import gzip
from math import gcd
from pathlib import Path
import json


def mult(A,B):
    out=[{} for _ in A]
    for i,r in enumerate(A):
        c=out[i]
        for j,x in r.items():
            for k,y in B[j].items(): c[k]=c.get(k,0)+x*y
        out[i]={k:x for k,x in c.items() if x}
    return out


def tpair(A,B):
    return sum(x*B[j].get(i,0) for i,r in enumerate(A) for j,x in r.items())


def tr(A): return sum(r.get(i,0) for i,r in enumerate(A))


def rank_q(A):
    D={}
    for row in A:
        f={i:F(x) for i,x in row.items()}
        while f:
            j=min(f)
            if j not in D:
                c=f[j];D[j]={k:x/c for k,x in f.items()};break
            c=f[j]
            for k,x in D[j].items():
                b=f.get(k,0)-c*x
                if b:f[k]=b
                else:f.pop(k,None)
    return len(D)


def loaded(path):
    Ts=[]
    with gzip.open(path,'rt') as f:
        tag,m,n,p,r=f.readline().split();assert tag=='FMMQ1';m,n,p,r=map(int,(m,n,p,r))
        for line in f:
            seq=list(map(int,line.split())); pos=2;T=[]
            for u,v in ((m,n),(n,p),(p,m)):
                cnt=seq[pos];pos+=1;rows=[{} for _ in range(u)]
                for i in range(pos,pos+2*cnt,2):
                    a,b=divmod(seq[i],v);rows[a][b]=seq[i+1]
                pos+=2*cnt;T.append(rows)
            assert pos==len(seq);Ts.append(T)
    assert len(Ts)==r
    return (m,n,p),Ts


def single(T):
    a,b,c=T; ab=mult(a,b);bc=mult(b,c);ca=mult(c,a)
    abc=mult(ab,c); x=tr(abc);y=tpair(abc,abc)
    ranks=tuple(rank_q(q) for q in (a,b,c,ab,bc,ca,abc))
    if x:
        z=tpair(mult(abc,abc),abc)
        q=(1,F(y,x*x),F(z,x**3))
    elif y:
        sq=mult(abc,abc);z=tpair(sq,abc);w=tpair(sq,sq)
        q=(2,F(z*z,y**3),F(w,y*y))
    else:
        q=(0,)
    return ranks,q,x


def mixed(i,j,T,self_tr):
    if i==j:return ('self',)
    P=T[i];Q=T[j]
    U=[self_tr[i]*self_tr[j]]
    for a in range(3):
        angles=[x!=a for x in range(3)]
        f=[(P if t else Q)[x] for x,t in enumerate(angles)];g=[(Q if t else P)[x] for x,t in enumerate(angles)]
        U.append(tpair(mult(f[0],f[1]),f[2])*tpair(mult(g[0],g[1]),g[2]))
    z=gcd(*U)
    if not z:return tuple(U)
    sign=next(x for x in U if x)>0
    return tuple(x//(z if sign else -z) for x in U)


def anchored(T,cap=40):
    hist=defaultdict(list);S=[];xx=[]
    for j,w in enumerate(T):
        rr,ss,tt=single(w);sig=(rr,ss);hist[sig].append(j);S.append(sig);xx.append(tt)
    fixed=[v[0] for v in hist.values() if len(v)==1]
    print('initial uniques',len(fixed),'groups',len(hist),flush=True)
    changed=0
    while len(fixed)>changed and len(fixed)<cap:
        sig=defaultdict(list)
        for j in range(len(T)):
            k=(S[j],tuple(mixed(j,i,T,xx) for i in fixed[changed:]));sig[k].append(j);S[j]=k
        more=[v[0] for v in sig.values() if len(v)==1 and v[0] not in fixed]
        changed=len(fixed);fixed.extend(more)
        print('after',changed,'new',len(more),'total',len(fixed),flush=True)
    return fixed,S


if __name__=='__main__':
    root=Path(__file__).resolve().parents[3] / 'schemes'
    d,T=loaded(root/'13x14x14_m1537_Q.txt.gz')
    f,S=anchored(T)
    print('fixed',f[:100],len(f),'classes',len(set(S)))


def sign_rank(S,T):
    n=len(S);prods=[[mult(T[i][0],T[j][1]) for j in S] for i in S]
    D={}; pivot_source=[]; candidates=0
    for a,i in enumerate(S):
        for b,j in enumerate(S):
            X=prods[a][b]
            for c,k in enumerate(S):
                v=tpair(X,T[k][2])
                if not v:continue
                candidates+=1;x=(1<<a)^(1<<(n+b))^(1<<(2*n+c))
                while x:
                    p=x.bit_length()-1
                    if p in D:x^=D[p]
                    else:D[p]=x;pivot_source.append((i,j,k,v));break
                if len(D)==3*n-2:
                    return len(D),pivot_source,candidates
    return len(D),pivot_source,candidates


def intertwiner(d,S,T,prime=257):
    U=sum(i*i for i in d);offset=(0,d[0]*d[0],d[0]*d[0]+d[1]*d[1])
    piv={};nrows=0;used=set()
    for i in S:
        for j in range(3):
            A=T[i][j];l=(j+1)%3;a,b=d[j],d[l]
            t=[{} for _ in range(b)]
            for e,row in enumerate(A):
                for f,x in row.items():t[f][e]=x
            for u in range(a):
                for v in range(b):
                    R={offset[j]+u*a+k:x%prime for k,x in t[v].items() if x%prime}
                    R.update({offset[l]+k*b+v:(-x)%prime for k,x in A[u].items() if x%prime})
                    nrows+=1
                    while R:
                        k=min(R);w=R[k]
                        if k not in piv:
                            inv=pow(w,-1,prime)
                            piv[k]={t:x*inv%prime for t,x in R.items()};used.add(i);break
                        for e,x in piv[k].items():
                            y=(R.get(e,0)-w*x)%prime
                            if y:R[e]=y
                            else:R.pop(e,None)
                    if len(piv)==U-1:
                        return dict(variables=U,prime=prime,rank_mod_prime=len(piv),tested_equations=nrows,
                                    anchor_indices_used=sorted(used))
    return dict(variables=U,prime=prime,rank_mod_prime=len(piv),tested_equations=nrows,anchor_indices_used=sorted(used))


def cyclic_pairs(T):
    return [[mult(W[(j+1)%3], W[(j+2)%3]) for j in range(3)] for W in T]


def mixed_cached(i,j,T,pp,xx):
    num=[xx[i]*xx[j]]
    num.extend(tpair(T[i][a],pp[j][a])*tpair(T[j][a],pp[i][a]) for a in range(3))
    z=gcd(*num)
    if not z:return tuple(num)
    if next(x for x in num if x)<0:z=-z
    return tuple(x//z for x in num)


def refine_once(rootlabels,anchor,T,pp,xx):
    hist=defaultdict(list);S=[]
    for i,base in enumerate(rootlabels):
        sig=(base,mixed_cached(i,anchor,T,pp,xx))
        S.append(sig);hist[sig].append(i)
    return [v[0] for v in hist.values() if len(v)==1],S
