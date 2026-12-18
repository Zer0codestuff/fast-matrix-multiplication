"""Certify E20+B1 new global pair dependencies in Q(m), periodic-orbit normalization."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from math import prod
import json,sys
from sympy import sympify,Poly,QQ,Symbol
from edge_pair_symbolic_universal import setup
from five_cut_symbolic import K,m,one,zero,eval_at,virtual_sum,vs,row_options
from certify_dense_global_pivot_symbolic import canon,fall,pop
HERE=Path(__file__).resolve().parent;B=HERE.parent/'astra-B';sys.path.append(str(B))
from certify_e20_boundary_completion import canon as label_canon,key_coords,load_map,tag
M0=7


def tt(T):return T[0],tuple(T[1]),T[2]
def popm(t):return 1<<(t-6) if t>=6 else 0

def setup_B():
    start=perf_counter();f=setup(with_fresh=True);X=load_map();DD=json.load(open(B/'E20-COMPLETION-STRUCTURE-d19.json'));d=DD['d'];R={}
    @memo(480000)
    def raw(j,T,u,v):
        Q,H=label_canon(T);H=H.copy()
        uu,vv=tuple((a,x if x<6 else H.setdefault(x,6+len(H))) for a,x in (u,v))
        return f(j,Q,uu,vv)
    @memo(360000)
    def cp(j,T,u,v):
        q=raw(j,T,u,v)
        if j==2:q+=sum((virtual_sum((*T[1],u[1],v[1]),lambda b:raw(2,T,(a,b),(0,0))*X.get(key_coords((a,b),u,v),zero)) for a in (0,1)),zero)
        return q
    for G in DD['groups']:
        assert G['mode']==1
        for pair,iszero in G['pairs']:
            h,k=map(lambda t:label_canon(tag(t,d))[0],pair)
            if h in R:continue
            rat=[]
            for j in (0,2):
                K0=set(vs(*h[1],*k[1]));L=list(coords(j));Q=list(coords((j+1)%3));success=False
                for u,v in product(L,Q):
                    y=cp(j,h,u,v)
                    if y:rat.append(cp(j,k,u,v)/y);success=True;break
                assert success,(h,k,j)
            R[h]=k,rat[0]*rat[1]
    print('completion data',len(R),'sec',round(perf_counter()-start,1),flush=True)
    def val(j,T,u,v):
        y=cp(j,T,u,v)
        if j==1:
            H,L=label_canon(T)
            if H in R:
                Q,r=R[H];L={y:x for x,y in L.items()};P0=(Q[0],tuple(L.get(a,a) for a in Q[1]),Q[2]);y+=r*cp(j,P0,u,v)
        return y
    return val

def gauge(T):
    k,V,b=T;t=m+4
    if k in ('edge','C17'):return one
    if k in ('triangle','triangle_cube'):return (1 if b==0 else -1)*(-t if -1 in V else one)
    if k=='boundary':
        if b>=24:return t*(t+1)*(1 if b==24 else -1)
        return (-t,-t,-t,-t,-t,t,2*t,2*t)[b//3]
    if b<6:return -t
    return -(-1,-1,1,1)[b-6]*(-1,1,-1,1)[b-6]*t**3/8

def coords(j):
    D=[{(0,0)},set(),{(0,2)}]
    return [q for q in row_options(j,5) if q not in D[j]]+list(product(range(2),range(6,6+M0)))


def factor(C,j,T):
    V=[];den=zero.denom
    labels=set(vs(*T[1]));k=max(labels,default=5)+1
    def f(u,v):
        x,y=u[1],v[1]
        if x>=6 and x not in labels:
            u=(u[0],k)
            if y>=6 and y not in labels:v=(v[0],k+int(x!=y))
        elif y>=6 and y not in labels:v=(v[0],k)
        return u,v
    M={}
    for u,v in product(coords(j),coords((j+1)%3)):
        h=f(u,v)
        if h not in M:M[h]=C(j,T,*h)
        w=M[h]
        if w:V.append((u,v,w,popm(u[1])|popm(v[1])));den=den.lcm(w.denom)
    return [(u,v,w.numer*den.exquo(w.denom),s) for u,v,w,s in V],den

def orbcol(C,T,j):
    a,b=(j+1)%3,(j+2)%3;U,dn=factor(C,a,T);V,dm=factor(C,b,T);d=dn*dm;rows={};tagmask=0
    for u in T[1]:tagmask|=popm(u)
    a=tagmask.bit_count();sigma=3 if a==3 and T[0]=='triangle_cube' else 1
    for x,y,f,s in U:
        for u,v,g,t in V:
            o=canon((x,y,u,v));q=((s|t)&~tagmask).bit_count();key=(o,q);p=f*g
            if key in rows:rows[key]+=p
            else:rows[key]=p
    out=defaultdict(lambda:zero)
    for (o,q),v in rows.items():
        if not v:continue
        b=len({t for _,t in o if t>=6});e=a+q-b;assert e>=0
        out[o]+=fall(m-b,e)*K((v,d))/(sigma*fall(M0-a,q))
    return {k:v for k,v in out.items() if v}

def check_small(C,Q):
    R=[]
    for q in Q:
        j=q['mode'];assert j==1;ans={};W=defaultdict(lambda:zero)
        for t,v in q['coefficients']:
            t=tt(t);v=F(v);assert v in (-17,-1,1,17)
            z=v.numerator*one if abs(v)==1 else (1 if v>0 else -1)*(m+4)
            e=z/gauge(t);ans[t]=e
            for u,w in orbcol(C,t,j).items():W[u]+=e*w
        bad=[(k,str(s)) for k,s in W.items() if s];assert not bad,(q['index'],len(bad),bad[:2])
        R.append(dict(mode=j,index=q['index'],coefficient_orbits=len(W),support=len(ans),raw_weight_absorbed_relation=[[t,str(q)] for t,q in ans.items()],poles=[]))
        print('symbolic small',len(W),len(ans),'pivots',[(t,str(q)) for t,q in ans.items() if t[0]=='boundary'],flush=True)
    return R

def main():
    t0=perf_counter();C=setup_B();D=json.load(open(HERE/'E20-B1-rational-pair-kernel-certification-d19-from65521.json'))['verified'];R=check_small(C,D)
    P=HERE/'E20-B1-symbolic-extra-pair-kernels.json';P.write_text(json.dumps(dict(domain='integer d>=13',weighted_gauge='weights absorbed in A',relations=R,runtime_seconds=perf_counter()-t0),indent=2)+'\n')


def raw_relations():
    R=json.load(open(HERE/'E20-B1-rational-pair-kernel-certification-d19-from1000000007.json'))['verified'];t=m+4
    formulas={F(19,2):(m+6)/2,F(289,18):t*t/(t+1),F(289,6):3*t*t/(t+1)}
    rho=[]
    for q in R:
        D={}
        for k,w in q['coefficients']:
            T=tt(k);y=eval_at(gauge(T),13);r=F(w)/F(int(y.numerator),int(y.denominator));s=abs(r)
            c=K(s.numerator)/s.denominator if s.denominator==1 else formulas[s]
            y=eval_at(c,13);assert F(int(y.numerator),int(y.denominator))==s,(T,s,y);D[T]=c if r>0 else -c
        rho.append((q['mode'],q['index'],D))
    return rho

def verify_full(j,k):
    start=perf_counter();C=setup_B();D=next(x for a,b,x in raw_relations() if a==j and b==k);W=defaultdict(lambda:zero);n=0
    for i,(T,c) in enumerate(D.items()):
        for u,w in orbcol(C,T,j).items():W[u]+=c*w;n+=1
        if (i+1)%20==0:print('checked columns',i+1,len(D),'rows',len(W),'sec',round(perf_counter()-start,1),flush=True)
    bad=[(k,str(s)) for k,s in W.items() if s];assert not bad,(j,k,len(bad),bad[:2])
    R=dict(mode=j,index=k,domain='integer d>=13',coefficient_orbits=len(W),nonzero_entries=n,support=len(D),raw_weight_absorbed_relation=[[t,str(q)] for t,q in D.items()],poles=[],runtime_seconds=perf_counter()-start)
    (HERE/f'E20-B1-symbolic-extra-pair-kernel-j{j}-index{k}.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items() if not isinstance(v,list)},flush=True)

def check_bracket():
    start=perf_counter();C=setup_B();R=raw_relations();H=R[-1][-1]
    Q=[clear for j,k,clear in R if j==1];piv0=[('boundary',(0,),12),('boundary',(1,),8),('boundary',(1,),11)];piv1=('boundary',(1,),1)
    assert all(T not in H for T in piv0);assert H[piv1]
    from sympy.polys.matrices import DomainMatrix
    from sympy import Matrix
    A=Matrix([[q.get(T,zero).as_expr() for T in piv0] for q in Q]);assert A.det()==1 or A.det()==-1,A
    print('pivots',piv0,piv1,'det',A.det(),'last coefficient',H[piv1],flush=True);rows=[]
    for i,Q0 in enumerate(Q):
        W=defaultdict(lambda:zero);deg=0;cnt=0
        for T in set(Q0)&set(H):
            c=H[T]*Q0[T];U,den=factor(C,0,T);S=0
            for u in T[1]:S|=popm(u)
            a=S.bit_count();sigma=3 if a==3 and T[0]=='triangle_cube' else 1
            for u,v,q,s in U:
                R0=canon((u,v));b=len({t for h,t in R0 if t>=6});x=(s&~S).bit_count();e=a+x-b;assert e>=0
                W[R0]+=c*fall(m-b,e)*K((q,den))/(sigma*fall(M0-a,x));cnt+=1
        bad=[(x,str(v)) for x,v in W.items() if v];assert not bad,(i,len(bad),bad[:2]);rows.append(dict(mode1_kernel=i,orbits=len(W),entries=cnt,overlap=len(set(Q0)&set(H))))
        print('bracket',rows[-1],'sec',round(perf_counter()-start,1),flush=True)
    (HERE/'E20-B1-symbolic-compatibility.json').write_text(json.dumps(dict(first_axis_pivots=piv0,other_axis=piv1,brackets=rows,cumulative_extra=4,rank='R_LITA(2d)-60d-7',pivot_minor_det=str(A.det()),last_pivot_coefficient=str(H[piv1]),domain='d>=13'),indent=2)+'\n')

if __name__=='__main__':
    if len(sys.argv)==1:main()
    elif sys.argv[1]=='bracket':check_bracket()
    else:verify_full(int(sys.argv[1]),int(sys.argv[2]))
