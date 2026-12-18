"""Exact contact-driven rank-preserving multimode search near D13 for 34 dirty terms."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from collections import defaultdict, Counter
import math,json,sys,random
import numpy as np
from invariant_gauge import val3
from verify_tensor import read
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
FILE=Path('FMM-D13-313-35-dirty-scheme.json')
dims,raw,_,_,sha=read(FILE)

from sympy import Matrix
from packet_313_rational_nonflip_families import write_germ,candidate,physical as physical18
W0=json.load(open('packet_D13_span_wave_result.json'))['waves']
base=set(json.load(open('packet_18_residue_result.json'))['rows'][1]['ids'])
ids=tuple(sorted(base|{q for R in W0[5]['joins'] if set(R['first'])==base for q in R['second']}))
assert len(ids)==30

length=[dims[i]*dims[(i+1)%3] for i in range(3)]
coord=[];basis=[]
for j,n in enumerate(length):
    F=[dict(raw[i][j+1]) for i in ids]
    s,B,C=smith([[z.get(k,0) for z in F] for k in range(n)])
    coord.append([tuple(s[i]*t[j] for i,t in enumerate(C)) for j in range(len(ids))]);basis.append(B)

def primitive(u):
    r=[Q(x) for x in u];m=math.lcm(*(a.denominator for a in r));v=[int(a*m) for a in r]
    g=math.gcd(*v)
    if not g:return Q(0),tuple(v)
    if next(a for a in v if a)<0:g=-g
    return Q(g,m),tuple(x//g for x in v)

def norm(w,Z):
    out=[]
    for t in Z:
        a,b=primitive(t);w*=a;out.append(b)
    return (w,*out)

def canonical(x):return tuple(sorted(z for z in x if z[0]))
START=canonical(norm(raw[old][0],[coord[j][i] for j in range(3)]) for i,old in enumerate(ids))

def inside(d):
    while d%3==0:d//=3
    return d==1

def score(V):
    vals=[val3(x[0]) for x in V]
    outside=sum(not inside(x[0].denominator) for x in V)
    return (len(V),sum(t<0 for t in vals),-sum(min(0,t) for t in vals),outside)

def vec(u,v,t):return [Q(a)+t*b for a,b in zip(u,v)]
def pair_op(V,i,j,k,t):
    # Shared kth factor. Target atom i's cyclic-next factor, atom j's other.
    a,b=(k+1)%3,(k+2)%3
    wi,*I=V[i];wj,*J=V[j]
    I[a]=vec(I[a],J[a],t)
    J[b]=vec(J[b],I[b],-t*wi/wj)
    L=list(V);L[i]=norm(wi,I);L[j]=norm(wj,J)
    return canonical(L)

def nparen(u,v,h):
    i=next((k for k,(a,b) in enumerate(zip(u,v)) if a or b),None)
    if i is None:return
    q=next((k for k,(a,b) in enumerate(zip(u,v)) if u[i]*b-v[i]*a),None)
    if q is None:return
    d=u[i]*v[q]-u[q]*v[i]
    p=Q(h[i]*v[q]-h[q]*v[i],d);r=Q(u[i]*h[q]-u[q]*h[i],d)
    if p and r and all(p*a+r*b==x for a,b,x in zip(u,v,h)):
        return r/p

def residue(t):
    if val3(t):return None
    return t.numerator*pow(t.denominator,-1,3)%3

def coeffs(u,v,D,small,D2=None):
    data={}
    def add(t,g):
        t=Q(t)
        if not t or t in data:return
        if abs(t.numerator)<=150 and t.denominator<=150:
            data[t]=g
    for h in D:
        t=nparen(u,v,h)
        if t:add(t,'contact')
    for a,b in zip(u,v):
        if a and b:add(Q(-a,b),'coordinate')
    # A 3-adic direction can cancel even if no integer coordinate does.
    for t in small:add(t,'metric')
    if D2:
        for h in D2:
            t=nparen(u,v,h)
            if t:add(t,'pair-plane')
    return data

def ext(V,aggressive=False):
    G=[defaultdict(list) for _ in range(3)]
    for i,z in enumerate(V):
        for j in range(3):G[j][z[j+1]].append(i)
    for k,H in enumerate(G):
      a,b=(k+1)%3,(k+2)%3
      for I in H.values():
       for i0,j0 in combinations(I,2):
        for i,j in [(i0,j0),(j0,i0)]:
            x,y=V[i],V[j]
            X=list(G[a]);Y=list(G[b])
            sm=[Q(-1),Q(1),Q(1,3),Q(-1,3),Q(3),Q(-3)] if aggressive else [Q(-1),Q(1)]
            U=coeffs(x[a+1],y[a+1],X,sm)
            for s,p in coeffs(y[b+1],x[b+1],Y,sm).items():
                t=-s*y[0]/x[0]
                if abs(t.numerator)<=150 and t.denominator<=150 and t not in U:U[t]=p
            for t,p in U.items():
                L=pair_op(V,i,j,k,t)
                if L==V:continue
                s=score(L)
                if s[-1]:continue
                yield L,(k,t,p),s

def key(V,s,seed):
    # Secondary mobility rewards new equal-direction contacts before small-coefficient bias.
    v=sum(len(V)-len(set(z[k] for z in V)) for k in range(1,4))
    h=sum(max(abs(y) for y in z[k]).bit_length() for z in V for k in range(1,4))
    return (s[0],s[1],s[2],-v,h,seed)

def physical(z):
    w,*F=z
    V=[]
    for k,p in enumerate(F):
        a=[sum(u*b for u,b in zip(p,r)) for r in zip(*basis[k])]
        V.append([(j,int(x)) for j,x in enumerate(a) if x])
    return dict(w=str(w),factors=V)


def seeds():
    A=[]
    for ax,B in enumerate(basis):
        M=Matrix(B);_,pv=M.rref();pv=list(pv);MM=M[:,pv].inv()
        A.append((pv,MM))
    G=write_germ()
    S=[]
    for g in G:
        Y=[]
        prob=[Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(3),Q(-3),Q(1,3),Q(-1,3),Q(-1,9)]
        for t in prob:
            Z=candidate(g,t)
            if Z is None:continue
            R=canonical(Z)
            if score(R)[-1] or score(R)[:3]>(18,9,11):continue
            O={}
            for j in sorted({i for i,k in g['affected']}):
                v=physical18(Z[j]);p=[]
                for ax,h in enumerate(v['factors']):
                    F=dict(h);I,N=A[ax];r=Matrix(1,len(I),[F.get(i,0) for i in I])*N
                    assert all(s.q==1 for s in r)
                    p.append(tuple(int(s) for s in r))
                O[g['ids'][j]]=norm(Q(v['w']),p)
            Y.append((t,O))
        S.append(Y)
    R=[]
    for W in __import__('itertools').product(*S):
        X={}
        for t,O in W:X.update(O)
        V=canonical([X.get(old,norm(raw[old][0],[coord[j][i] for j in range(3)])) for i,old in enumerate(ids)])
        z=score(V)
        if z[-1] or z[:3]>score(START)[:3]:continue
        pe=(("nonflip",str(tuple(str(t) for t,_ in W)), "wave6"),)
        R.append((V,pe))
    print('seed_count',len(R),flush=True)
    return R
def main(maxdepth=12,width=80):
    S=seeds();inc=dict(S);inc[START]=()
    rr0=random.Random(9217)
    if len(inc)>width:
        extra=list(inc.items());rr0.shuffle(extra);inc=dict(extra[:width]);inc[START]=()
    seen=set(inc);best=score(START);hist=Counter()

    rr=random.Random(274)
    for d in range(1,maxdepth+1):
        cand={};scount=Counter()
        for V,st in inc.items():
            for L,op,s in ext(V,aggressive=(d<4 or d%4==0)):
                if L in seen:continue
                seen.add(L);scount[s[:3]]+=1
                path=st+((op[0],str(op[1]),op[2]),)
                if s[:2]<best[:2]:
                    r=dict(sha=sha,ids=ids,score=s,path=path,replacement=[physical(t) for t in L])
                    Path('packet_30_nonflip_pivot_beam_winner.json').write_text(json.dumps(r,indent=2)+'\n')
                    print(r['score'],r['path'],flush=True)
                    return
                cand[L]=(key(L,s,rr.random()),path)
        top=sorted(cand.items(),key=lambda z:z[1][0])
        inc={L:p for L,(_,p) in top[:width]}
        hist[d]=dict(total=len(cand),status={str(k):v for k,v in scount.items()},leader=top[0][1][0] if top else None)
        print(d,hist[d],flush=True)
        Path('packet_30_nonflip_pivot_beam_result.json').write_text(json.dumps(dict(start=best,steps=hist,seen=len(seen)),indent=2)+'\n')
        if not inc:break

if __name__=='__main__':main(*map(int,sys.argv[1:]))
