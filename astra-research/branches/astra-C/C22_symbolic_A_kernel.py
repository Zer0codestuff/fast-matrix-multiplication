"""Verify the final A gauge using an exact orbit sum of B⊗C over Q(m)."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import product
import math,json,sys
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,C,eval_at,canonical
from C22_symbolic_ghost import psi,C_adjusted
from C22_symbolic_mine_A import as_tuple

M0=7;t=m+4

def fall(x,e):return math.prod(x-j for j in range(e))
def big(v):return (1<<(v-6)) if v>=6 else 0

@memo(None)
def canon(I):
    z={};return tuple((a,v if v<6 else z.setdefault(v,6+len(z))) for a,v in I)

def allcoords(a):
    deleted= {(1,2),(1,3),(1,0),(0,2),(0,3),(0,0)} if a==0 else set()
    return [(u,v) for u,v in product(range(2),range(6+M0)) if (u,v) not in deleted]

@memo(None)
def coform(J,a,T,u,v):
    T,u,v=canonical(T,u,v)
    return C_adjusted(J,T,u,v) if a==2 else co(0,a,T,u,v)

def form(J,a,T):
    X=[];qq=one.denom
    for u,v in product(allcoords(a),allcoords((a+1)%3)):
        f=coform(J,a,T,u,v)
        if f:X.append((u,v,f,big(u[1])|big(v[1])));qq=qq.lcm(f.denom)
    return [(u,v,f.numer*qq.exquo(f.denom),s) for u,v,f,s in X],qq

def orbcol(J,T,mult):
    A,dn=form(J,1,T);B,dm=form(J,2,T);d=dn*dm;raw={};tagmask=0
    for v in T[1]:tagmask|=big(v)
    a=tagmask.bit_count();u0={};
    for u,v,p,k in A:
        for w,x,q,l in B:
            o=canon((u,v,w,x));j=((k|l)&~tagmask).bit_count();h=(o,j);z=p*q
            if h in raw:raw[h]+=z
            else:raw[h]=z
    X=defaultdict(lambda:zero)
    for (o,q),v in raw.items():
        if v:
            b=len({t for _,t in o if t>=6});e=a+q-b
            assert e>=0
            X[o]+=mult*fall(m-b,e)*K((v,d))/fall(M0-a,q)
    return {k:v for k,v in X.items() if v}

def coefs():
    groups=[one,3*one,t,2*t,3*t,t*(t+2),t*(t+1),t**3/8,3*t**3/(t+1)];M={}
    for q in groups:
        for s in (-1,1):
            v=q*s;key=tuple(F(str(eval_at(v,d-6))) for d in (14,16));assert key not in M;M[key]=v
    raw=[]
    for n,g in ((28,16224),(32,1612800)):
        j=json.loads((C/f'C-FMM-26-mine-A-n{n}.json').read_text());assert not j['partial'] and not j['unequal'];raw.append({as_tuple(p):F(v)/g for p,v in j['coeffs']})
    assert raw[0].keys()==raw[1].keys();return {p:M[v,raw[1][p]] for p,v in raw[0].items()}

def run():
    d=14;L,R=basis_pivots(d,3);Z=E_labels(d);J=Joint([E_symbolic(Z[i],d) for i in R],2);J0=Joint([E_symbolic(Z[i],d) for i in L],0);MULT=Counter(E_symbolic(r,d) for r in Z);weights=coefs();H={};seen=set()
    for i,(tag,c) in enumerate(sorted(weights.items()),1):
        T=decode(tag);a=len({x for x in T[1] if x>=6});w=MULT[tag]*one/fall(d-6,a);
        U=orbcol(J,T,w*c);seen.update(U)
        for h,v in U.items():
            s=H.get(h,zero)+v
            if s:H[h]=s
            elif h in H:del H[h]
        if i%20==0:print('paired symbolic audit',i,len(weights),len(seen),len(H),flush=True)
    print('orbit residual',len(seen),len(H),flush=True);assert not H,[(k,str(v)) for k,v in list(H.items())[:10]]
    pre=decode(('edge',('f1','f4'),(4,)));other=decode(('edge',('f1','f4'),(11,)));c=weights['edge',('f1','f4'),(11,)]/weights['edge',('f1','f4'),(4,)];
    vp=list(coords(other,0));assert any(J0.linear(other,u,v) for u,v in vp);assert all(J0.linear(other,u,v)==c*J0.linear(pre,u,v) for u,v in vp)
    assert all(not weight for tag,weight in weights.items() if tag[0]=='boundary' and tag[1][0] in ('f0','f2','f3') and tag[2][0] in [0,14,15,16,23])
    report=dict(orbits=len(weights),paired_coordinates=len(seen),residuals=len(H),pivot=('edge',(1,4),4),second_deletion=('edge',(1,4),11),coeffs=[(p,str(v)) for p,v in sorted(weights.items())]);
    (C/'C-FMM-26-symbolic-A-kernel.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k!='coeffs'},flush=True)

if __name__=='__main__':run()
