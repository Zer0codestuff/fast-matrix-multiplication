#!/usr/bin/env python3
'''Enumerate exact external-contact bases of the two three-product conics.'''
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from collections import defaultdict,Counter
from flint import fmpq_mat as M
import json,random,time,argparse,sympy as sp
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic
from fmm_a2160_exact_nonnative17_curve import same
from fmm_a1245_portal_jet_rank_cleanup import shorten
from fmm_a1373_bridge_local_flip_beam import factor_key,contacts

def basisnull(R):
    n=len(R[0])if R else 3
    T=M([[str(x)for x in r]for r in R]);D,s=T.rref();H=[];J=[]
    for i in range(s):J.append(next(j for j in range(n)if D[i,j]))
    for j in range(n):
        if j in J:continue
        u=[Q(0)]*n;u[j]=Q(1)
        for i,k in enumerate(J):u[k]=-Q(str(D[i,j]))
        H.append(u)
    return H

def tr(v):return [list(u)for u in zip(*v)]
def unit(V):
    x=next((x for x in V if x),None)
    return tuple(Q(z)/Q(x) for z in V)if x else None

def lin(P,w):return [sum(a*b for a,b in zip(u,w))for u in zip(*P)]
def cross(a,b):return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def dot(x,y):return sum(u*v for u,v in zip(x,y))

def selector(T,I):
    A=[T[i][0]for i in I];U=[T[i][1]for i in I];V=[T[i][2]for i in I];L=[elim([vec_dic(x)for x in W])for W in (A,U,V)];d=[len(R)for R,p in L];assert d==[3,2,2]
    def cd(w,h):
        x,v=L[h][1](vec_dic(w));return None if x else [v.get(j,0)for j in range(d[h])]
    M0=[[[u*v for v in cd(w,2)]for u in cd(y,1)]for y,w in zip(U,V)];M0=[[x for r in X for x in r]for X in M0];
    t=sp.symbols('x y z');a,b,c,e=lin(M0,t);D=sp.factor_list(a*e-b*c)[1];assert len(D)==2
    H=[tuple(Q(sp.Rational(sp.expand(L0).coeff(v)))for v in t)for L0,k in D if k==1];assert len(H)==2
    R={unit([int(i==j)for i in range(3)])for j in range(3)};A0=[]
    for v in T:
        w=cd(v[0],0)
        if w is not None:A0.append(w)
        for h in (1,2):
            b=cd(v[h],h)
            if b is None:continue
            ell=(b[1],-b[0]);Q0=[tuple(dot(ell,[m[r],m[r+2]])for m in M0)for r in range(2)] if h==1 else [tuple(dot(ell,m[2*r:2*r+2])for m in M0)for r in range(2)];A0.extend(Q0)
    for L0 in H:
        B=basisnull([L0]);assert len(B)==2
        for i in range(-2,3):R.add(unit(lin(B,(1,i))))
        R.add(unit(B[1]))
        for x in A0:
            y=unit(cross(L0,x))
            if y:R.add(y)
    R=sorted(R);C0=[]
    # Term data before assembling A rows: switch only within the rank
    # one conic of the actual paired linear space.
    for w in R:
        q=lin(M0,w);i=next(i for i,x in enumerate(q)if x);a,b=divmod(i,2);row=q[2*a:2*a+2];col=[q[b+2*j]/q[i]for j in range(2)];
        assert all(q[2*i+j]==col[i]*row[j]for i,j in product(range(2),repeat=2))
        BC=[list(L[h][0])for h in (1,2)];U2=lin([list(f.get(i,0)for i in range(len(T[0][1])))for f in BC[0]],col);V2=lin([list(f.get(i,0)for i in range(len(T[0][2])))for f in BC[1]],row);C0.append((w,U2,V2))
    return C0,A

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic()
 p0='FMM-A2156-core22-alt4-lift-result-TERNARY-EXACT-0.json';Z=json.load(open(p0));T=[[[Q(v)for v in r]for r in t]for t in zip(*(Z[k]for k in 'uvw'))]
 I=[(0,1,5),(2,6,14)];U0=exact_tensor(T);best=23;O=[];L=[]
 for G in I:
    C,A=selector(T,G);d=exact_tensor([T[i]for i in G]);H=[]
    for U in combinations(C,3):
        V=M([[str(x)for x in u[0]]for u in U]).transpose()
        if not V.det():continue
        Q1=V.inv();F=[[lin(A,[Q(str(Q1[j,i]))for i in range(3)]),U[j][1],U[j][2]]for j in range(3)];assert exact_tensor(F)==d
        T0=[t for i,t in enumerate(T)if i not in G]+F
        S=[list(map(vec_dic,t))for t in T0];score=(contacts(S)[0],-max(max(abs(x.numerator),x.denominator)for z in F for y in z for x in y));H.append((score,F,S));
    H.sort(key=lambda z:z[0],reverse=True);print('group',G,'candidate dyad lines',len(C),'independent bases',len(H),'top contact score',H[0][0],flush=True);L.append(H);O.append(dict(group=G,candidates=len(C),bases=len(H),sampled=0))
    for score,F,S in H[:20]:
        if time.monotonic()-u>Q0.seconds:break
        R=shorten(S);O[-1]['sampled']+=1
        if len(R)<best:
            best=len(R);print('local reduced exact',best,'from group',G, flush=True)
            Path(f'FMM-A2166-alt23-{Q0.tag}-r{best}-verified-Q.json').write_text(json.dumps(dict(n=Z['n'],m=best,**{k:[[str(t[h].get(j,0))for j in range(Z['n'][h])]for t in R]for h,k in enumerate('uvw')}),separators=(',',':'))+'\n')
 if best>=22:
    R=[(x[0][0]+y[0][0],x[1],y[1])for x,y in product(L[0][:12],L[1][:12])];R.sort(key=lambda z:-z[0]);c=0
    for score,U,V in R:
        if time.monotonic()-u>Q0.seconds:break
        S0=[t for i,t in enumerate(T)if i not in set(sum((list(g)for g in I),[]))]+U+V;assert exact_tensor(S0)==U0
        R0=shorten([list(map(vec_dic,t))for t in S0]);c+=1
        if len(R0)<best:
            best=len(R0);print('coupled exact local reduction',best,flush=True)
            Path(f'FMM-A2166-alt23-{Q0.tag}-r{best}-verified-Q.json').write_text(json.dumps(dict(n=Z['n'],m=best,**{k:[[str(t[h].get(j,0))for j in range(Z['n'][h])]for t in R0]for h,k in enumerate('uvw')}),separators=(',',':'))+'\n')
    O.append(dict(combined=c))
 print('best',best,flush=True);Path(f'FMM-A2166-alt23-{Q0.tag}-two-L-atoms-result.json').write_text(json.dumps(dict(source=p0,best=best,results=O),indent=2)+'\n')
if __name__=='__main__':main()
