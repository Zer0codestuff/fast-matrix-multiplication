#!/usr/bin/env python3
'''Integrate the nonflip tangent, check all external and internal finite contacts.'''
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
from collections import defaultdict
import json,hashlib
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor
from fmm_a2130_independent_lifted_width8_exact import replay
from fmm_a2039_KW_rational_conic_reduction import load


def plus(v,w,c=1):return [a+c*b for a,b in zip(v,w)]
def mul(v,c):return [x*c for x in v]

def same(x,y):
 i=next((i for i,v in enumerate(x)if v),None)
 return i is not None and y[i]!=0 and mul(y,x[i]/y[i])==x

def param(x,v,y):
    z=range(len(x));i=next((i for i in z if y[i]),None)
    if i is None:return []
    for j in z:
        d=v[j]*y[i]-v[i]*y[j];e=x[i]*y[j]-x[j]*y[i]
        if d:
            t=e/d;return [t]if same(plus(x,v,t),y)else []
        if e:return []
    return [] # all parameters identical direction, not a new equality


def banks(G,t,T=None):
    a,b,c,d=G['basis'][0]
    e,f,g,h=G['basis'][1];x,y,z=G['basis'][2];r=plus(b,a,-1);q=plus(f,g);s=t/(1+t)
    return [[a,plus(e,q,t),x],[plus(b,a,t),plus(f,g,s),y],[plus(c,r,s),g,z],
            [mul(plus(d,a,t),-1),q,plus(x,y)],[r,plus(h,g,-s),plus(y,z)]]

def polys(A,B):
    Z=[defaultdict(Q)for k in range(4)]
    for i,j,k in product(range(2),repeat=3):
        S=Z[i+j+k]
        for (u,r),(v,s),(w,t) in product(*[[(q,z)for q,z in enumerate(x)if z]for x in (A[i],B[j][0],B[k][1])]):S[u,v,w]+=r*s*t
    return Z

def main():
    F=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));G=json.load(open('FMM-A2159-nonnative17-atom5-result.json'));I=G['support'];T=[[[Q(v)for v in r]for r in t]for t in zip(*(F[k] for k in 'uvw'))]
    for i in range(3):G['basis'][i]=[[Q(v.get(str(j),0))for j in range(len(T[0][i]))]for v in G['basis'][i]]
    a,b,c,d=G['basis'][0];e,f,g,h=G['basis'][1];x,y,z=G['basis'][2];r=plus(b,a,-1);q=plus(f,g)
    M=[(0,1,e,q,'t'),(1,0,b,a,'t'),(1,1,f,g,'s'),(2,0,c,r,'s'),(3,0,mul(d,-1),mul(a,-1),'t'),(4,1,h,mul(g,-1),'s')]
    O=[];trials={Q(0),Q(-2),Q(1),Q(2),Q(-1,2)}
    for j,axis,b0,v,name in M:
        for i,k in enumerate(T):
            if i in I:continue
            for u in param(b0,v,k[axis]):
                if name=='s'and u==1:continue
                t=u if name=='t'else u/(1-u)
                if t==-1:continue
                trials.add(t);O.append((I[j],axis,i,str(t)));print('finite external contact',O[-1],flush=True)
    base=exact_tensor([T[i]for i in I]);assert exact_tensor(banks(G,Q(0)))==base
    # For every t a direct rational identity: multiply by (1+t),
    # polynomial degree <= 2 after common denominator; checking four
    # distinct nonpole t proves the law coefficientwise over Q(t).
    for t in (Q(0),Q(1),Q(2),Q(-2)):
        S=banks(G,t);assert exact_tensor(S)==base
    V=[]
    for t in sorted(trials):
        N=[v for v in T];S=banks(G,t)
        for i,v in zip(I,S):N[i]=v
        assert exact_tensor(N)==exact_tensor(T)
        contacts=[(i,j,h)for i,j in combinations(range(len(N)),2)for h in range(3)if same(N[i][h],N[j][h])and not same(T[i][h],T[j][h])]
        print('t',t,'new contacts',contacts,flush=True)
        V.append(dict(t=str(t),contacts=[list(x)for x in contacts],height=max(abs(z)for p in N for q in p for z in q).__str__()))
        if t==Q(-2) or (contacts and t.denominator==1):
            path=Path(f'FMM-A2160-core17-param-{t.numerator}-{t.denominator}-exact.json');path.write_text(json.dumps(dict(n=[12,10,12],m=17,**{k:[[str(z)for z in N[i][h]]for i in range(17)]for h,k in enumerate('uvw')}),separators=(',',':'))+'\n')
    R=dict(pole=-1,external=O,trials=V,proof='rational identity in exact rank-one bank directions x,y,z,x+y,y+z')
    Path('FMM-A2160-nonnative17-exact-curve-result.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':main()
