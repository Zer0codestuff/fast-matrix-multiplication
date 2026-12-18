#!/usr/bin/env python3
'''Exact Lie generators and spectral projectors for all four 12-term rank16 axes.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,numpy as np
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_exact_tangents import chart,D,recon,P
from residual_public_rank16_ambient_support import roots
from math import lcm,gcd

def mat(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def trace(A):return sum(A[i][i] for i in range(len(A)))
def ma(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def ms(A,k):return [[v*k for v in x]for x in A]
def ident(d):return [[F(i==j) for j in range(d)] for i in range(d)]
def char(A):
    n=len(A);B=ident(n);I=B;R=[F(1)]
    for i in range(1,n+1):
        Y=mat(A,B);a=-trace(Y)/i;R.append(a);B=ma(Y,ms(I,a))
    return tuple(reversed(R))
def spec(A):
    ev=sorted(roots(char(A)));d=len(A);I=ident(d);O=[];J=[[F(0)]*d for i in range(d)]
    for q in ev:
        Y=I
        for w in ev:
            if w!=q:Y=mat(Y,ms(ma(A,ms(I,-w)),1/(q-w)))
        if mat(A,Y)!=ms(Y,q) or mat(Y,Y)!=Y:return ev,None
        J=ma(J,Y);O.append((q,Y))
    return ev,O if J==I else None

def main():
    n='4x4x4_48_201';J=json.loads((D/'public_rank16_rational_exact_tangents.json').read_text());J=next(x for x in J if x['name']==n);H=json.loads((D/'public_rank16_rational_local_tangent_support.json').read_text());H=next(x for x in H if x['name']==n);W,C,K=chart(n);V=[[F(x) for x in u] for u in J['exact_tangents']];out=[]
    for z in H['spaces']:
        I=z['changed_terms'];Q=list(map(F,z['parameters'][0]));t=[sum(q*v[j] for q,v in zip(Q,V)) for j in range(len(K))];E={(a,b,c):x for (a,b,c),x in zip(K,t)}
        A=[];B=[]
        for k,m,u in product(range(len(I)),range(3),range(8)):
            h=I[k];f=W[h][m];row=[F(0)]*(192+2*len(I));row[64*m+8*u:64*m+8*(u+1)]=f
            if m<2:row[192+2*k+m]=-f[u]
            else:row[192+2*k:192+2*k+2]=[f[u],f[u]]
            A.append(row);B.append(E.get((h,m,u),F(0)))
        for f in (0,64):A.append([F(i==f) for i in range(len(A[0]))]);B.append(F(0))
        X=np.array([[mod(x,P) for x in a] for a in A],dtype=np.int64);Y=np.array([[mod(x,P)] for x in B],dtype=np.int64)
        r,U,_=eliminate(X,P,Y);assert r==len(A[0]);assert not np.any(Y[r:]);V0=[recon(int(x)) for x in Y[:r,0]]
        assert all(sum(x*y for x,y in zip(a,V0))==b for a,b in zip(A,B))
        G=[[[V0[64*m+8*i+j] for j in range(8)] for i in range(8)] for m in range(3)];S=[spec(t) for t in G]
        print('axis',z['parameters'][0],'exact Lie generators checked','spectra',[[str(x) for x in v] for v,w in S],'split semisimple',all(x is not None for t,x in S),flush=True)
        R={'direction':z['parameters'][0],'changed_terms':I,'generators':[[[str(x) for x in r] for r in a] for a in G],'characteristic_polys':[list(map(str,char(a))) for a in G]}
        if all(x is not None for t,x in S):
            d=lcm(*(q.denominator for _,s in S for q,X in s));Q0=[[(int(q*d),Y) for q,Y in s] for _,s in S];minw=min(x for q in Q0 for x,T in q);maxw=max(x for q in Q0 for x,T in q)
            print('integer weights',[[k for k,T in s] for s in Q0],flush=True)
            R.update({'scale':d,'integer_projectors':[[[e,[[str(v) for v in r] for r in X]] for e,X in s] for s in Q0]})
        out.append(R)
    (D/'public_rank16_local_generators.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
