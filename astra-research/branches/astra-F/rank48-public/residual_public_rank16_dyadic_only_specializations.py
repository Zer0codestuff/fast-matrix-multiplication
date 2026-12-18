#!/usr/bin/env python3
'''Finite Bezout height certificates for rational axis points with every term denominator dividing four.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
import math,json,sys,time
from residual_public_rank16_verify_rational_curves import trim,add,mul,div,gcd,quo,evaluate
from residual_public_rank16_dyadic_curves import reciprocal
from residual_public_rank16_ambient_support import roots
from residual_public_rank16_two_step import decode
D=Path(__file__).resolve().parent

def neg(a):return tuple(-x for x in a)
def bez(a,b):
    aa=a;bb=b;s,t=(F(1),),();u,v=(),(F(1),)
    while b:
        q,r=div(a,b);a,b=b,r;s,u=u,add(s,neg(mul(q,u)));t,v=v,add(t,neg(mul(q,v)))
    assert len(a)==1
    s=tuple(x/a[0] for x in s);t=tuple(x/a[0] for x in t)
    d=math.lcm(*(x.denominator for x in s+t));s=tuple(x*d for x in s);t=tuple(x*d for x in t)
    assert add(mul(s,aa),mul(t,bb))==(F(d),)
    return d,s,t

def upper(x,p):
    lo=0;hi=x+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m**p<=x:lo=m
        else:hi=m
    return lo

def constraints(edges):
    best={}
    for i,j,aa,bb,m in edges:
        a=tuple(F(x)*4 for x in aa);b=tuple(map(F,bb));c=math.lcm(*(x.denominator for x in a+b))
        a=tuple(x*c for x in a);b=tuple(x*c for x in b);g=math.gcd(*(int(x) for x in a+b));a=tuple(x/g for x in a);b=tuple(x/g for x in b)
        n=max(len(a),len(b));a1=trim((F(0),)*(n-len(a))+tuple(reversed(a)));b1=trim((F(0),)*(n-len(b))+tuple(reversed(b)))
        d0,s0,t0=bez(a,b);d1,s1,t1=bez(a1,b1);v=math.lcm(d0,d1)
        F0=[]
        if n>len(b):F0.append((0,1,n-len(b)))
        for z in roots(b):
            c=(-F(z.numerator),F(z.denominator));k=0;B=b
            while True:
                Q,R=div(B,c)
                if R:break
                assert all(x.denominator==1 for x in Q);B=Q;k+=1
            assert k;F0.append((z.denominator,-z.numerator,k))
        for p,q,k in F0:
            h=upper(v,k);K=(p,q)
            if K not in best or h<best[K]['bound']:
                row=lambda a:[str(x) for x in a]
                best[K]={'linear':K,'power':k,'bound':h,'pair':(i,j),'identity_for_q':(row(a),row(b),d0,row(s0),row(t0),d1,row(s1),row(t1))}
    return best

def coefficient_functions(V):
    seen=set();S=[]
    for i,T in enumerate(V):
        U=[list(dict.fromkeys((a,b) for a,b in f if a)) for f in T]
        for k,r in enumerate(product(*U)):
            a=(F(1),);b=(F(1),)
            for x,y in r:a=mul(a,x);b=mul(b,y)
            g=gcd(a,b);a=quo(a,g);b=quo(b,g)
            v=b[0] if b[0] else next(x for x in b if x)
            a=tuple(x/v for x in a);b=tuple(x/v for x in b)
            if (a,b) in seen or len(a)<=len(b)==1:continue
            seen.add((a,b));S.append((i,k,a,b,'compact term coefficient'))
    return S

def main():
    n='4x4x4_48_201';A=json.loads((D/(n+'_public_rank16_verified_rational_curves_20_reparam.json')).read_text())+json.loads((D/(n+'_public_rank16_verified_rational_curves_20.json')).read_text());Z={}
    for x in A:Z.setdefault(tuple(x['direction']),x)
    J=json.loads((D/(n+'_public_rank16_dyadic_isotopy_axes.json')).read_text());out=[];start=time.monotonic()
    for row in J:
        d=tuple(row['direction']);T=Z[d];V=decode(T['curves']);S=constraints(coefficient_functions(V)+row['edges']);B=[(a,b) for a,b in combinations(S,2) if a[0]*b[1]!=a[1]*b[0]]
        if not B:print('insufficient line bounds',d,len(S),flush=True);continue
        x,y=min(B,key=lambda p:S[p[0]]['bound']*S[p[1]]['bound']);a,b=S[x]['bound'],S[y]['bound'];det=x[0]*y[1]-x[1]*y[0]
        print('axis',d,'bounds',x,a,y,b,'rectangle',4*a*b,'elapsed',round(time.monotonic()-start,1),flush=True)
        if 4*a*b>10000000:print('bound too large for this pass',flush=True);continue
        R=[];seen=set()
        for u,v in product(range(-a,a+1),range(-b,b+1)):
            if not u or not v:continue
            p=u*y[1]-v*x[1];q=x[0]*v-y[0]*u
            if p%det or q%det:continue
            p//=det;q//=det
            if q<=0 or math.gcd(p,q)!=1:continue
            z=F(p,q);assert z not in seen;seen.add(z)
            W=evaluate(V,z)
            if W is not None and all(4%F(q).denominator==0 for q,_ in W):R.append((str(z),W))
        U=[[[reciprocal(a,b) for a,b in f] for f in t] for t in V];W=evaluate(U,F(0))
        if W is not None and all(4%F(q).denominator==0 for q,_ in W):R.append(('infinity',W))
        print('closed',d,'height candidates',len(seen),'denominator≤4 in Z[1/2]',[x for x,_ in R],flush=True)
        out.append({'direction':d,'parameter':T.get('parameter'),'height_candidates':len(seen),'bounds':[S[x],S[y]],'dyadic_specializations':R})
    (D/(n+'_public_rank16_dyadic_only_specializations.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
