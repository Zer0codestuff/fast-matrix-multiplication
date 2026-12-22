#!/usr/bin/env python3
'''Projective circuit contact parameters on the rational nonflip curve (Q).'''
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as Q
from collections import Counter
import json,math,argparse,random,time
import sympy as sp
from fmm_a2160_exact_nonnative17_curve import plus,mul


def basis_poly():
    F=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));G=json.load(open('FMM-A2159-nonnative17-atom5-result.json'));I=G['support'];T=[[[Q(v)for v in r]for r in t]for t in zip(*(F[k]for k in 'uvw'))]
    for i in range(3):G['basis'][i]=[[Q(v.get(str(j),0))for j in range(len(T[0][i]))]for v in G['basis'][i]]
    a,b,c,d=G['basis'][0];e,f,g,h=G['basis'][1];x,y,z=G['basis'][2];r=plus(b,a,-1);q=plus(f,g)
    W=[[(u,[Q(0)]*len(u))for u in t]for t in T]
    W[I[0]][1]=(e,q);W[I[1]][0]=(b,a);W[I[1]][1]=(f,q);W[I[2]][0]=(c,plus(c,r));W[I[3]][0]=(mul(d,-1),mul(a,-1));W[I[4]][1]=(h,plus(h,g,-1));
    return W,I

def detpoly(A,P):
    n=len(A);D=[Q(0)]*(n+1)
    for perm,s in P:
        C=[Q(s)]
        for i,j in enumerate(perm):
            v,w=A[i][j];B=[Q(0)]*(len(C)+1)
            if not v and not w:break
            for k,c in enumerate(C):
                if v:B[k]+=c*v
                if w:B[k+1]+=c*w
            C=B
        else:
            for i,c in enumerate(C):D[i]+=c
    return tuple(D)

def symbolic(V,L,P,t):
    k=len(V);x=None;piece=0
    for I in L:
        A=[[(v[i],w[i])for i in I]for v,w in V]
        if any(all(not a and not b for a,b in u)for u in A):continue
        if any(all(not A[i][j][0] and not A[i][j][1] for i in range(k))for j in range(k)):continue
        C=detpoly(A,P)
        if not any(C):continue
        y=sp.Poly(list(reversed(C)),t,domain='QQ');piece+=1
        x=y if x is None else sp.gcd(x,y)
        if x.degree()==0:return False,piece
    if x is None:return None,piece
    return x.monic(),piece

def main():
 p=argparse.ArgumentParser();p.add_argument('--size',type=int,default=3);p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2168)
 W,I=basis_poly();t=sp.Symbol('t');k=Q0.size;dim=[len(W[0][h][0])for h in range(3)];S=[];C=[];st=Counter();K=set();
 from itertools import permutations
 P=[(p,(-1)**sum(p[i]>p[j]for i in range(k)for j in range(i+1,k)))for p in permutations(range(k))]
 for h in range(3):
    V=[w[h]for w in W];D=list(combinations(range(dim[h]),k));
    # Focus cheap generic certificates first; no rows skipped for a
    # candidate with a nontrivial gcd or persistent dependency.
    D.sort(key=lambda i:-sum(bool(v[j]or w[j]) for v,w in V for j in i))
    for J in combinations(range(len(W)),k):
        if time.monotonic()-u>=Q0.seconds:break
        if not any(j in I and any(V[j][1]) for j in J):continue
        s,m=symbolic([V[j]for j in J],D,P,t);st[h,'tested']+=1
        if s is None:
            S.append([h,J]);st[h,'persistent_dependent']+=1;continue
        if s is False:continue
        f=sp.factor_list(s)[1];R=[];Z=[]
        for l,r in f:
            if l.degree()==1:
                x,y=l.all_coeffs();z=-y/x
                if z not in (0,-1):R.append(str(z));K.add(str(z))
                else:Z.append(str(z))
            else:Z.append(str(l.as_expr()))
        C.append(dict(axis=h,slots=J,gcd=str(s.as_expr()),finite_rational=R,others=Z,minor_attempts=m));st[h,'special']+=1
        if R:print('new multiway contact',h,J,R,flush=True)
 print('size',k,'counts',sorted(st.items()),'new params',sorted(K),flush=True)
 Path(f'FMM-A2168-{Q0.tag}-size{k}-multiway-curve-circuit-result.json').write_text(json.dumps(dict(size=k,checked=[(x,y)for x,y in sorted(st.items())],persistent=S,special=C,rational=sorted(K)),indent=2)+'\n')
if __name__=='__main__':main()
