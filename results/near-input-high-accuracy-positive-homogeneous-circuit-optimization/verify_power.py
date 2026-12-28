#!/usr/bin/env python3
"""Literal exact Taylor jets in two log-directions with noninteger powers."""
from fractions import Fraction as Q
from collections import Counter
from math import factorial
import random,json
R=random.Random(74128392); checks=Counter()
def ck(b,k):
    assert b,k
    checks[k]+=1
def mat(n):return [[Q(0) for _ in range(n)] for _ in range(n)]
def out(a,b):return [[x*y for y in b] for x in a]
def rootint(x,d):
    lo=0;hi=max(1,x+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**d<=x:lo=m
        else:hi=m
    assert lo**d==x,(x,d)
    return lo
def power(c,r):
    u=Q(rootint(c.numerator,r.denominator),rootint(c.denominator,r.denominator));return u**r.numerator

def add(a,b):
    A=a.copy()
    for k,v in b.items():A[k]=A.get(k,Q(0))+v
    return A
def mul(a,b):
    A={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            if i+k<=2 and j+l<=1:A[i+k,j+l]=A.get((i+k,j+l),Q(0))+u*v
    return A
def sc(a,c):return {k:c*v for k,v in a.items()}
def jp(a,r):
    c=a[0,0];u=sc(a,1/c);u[0,0]-=1;b={(0,0):Q(1)};t=b;co=Q(1)
    for k in range(1,4):
        t=mul(t,u);co*=Q(r-k+1,k);b=add(b,sc(t,co))
    return sc(b,power(c,r))
def jet(gates,v,raw,deg,factor,i,d):
    z=[]
    for g,spec in enumerate(gates):
        op=spec[0]
        if op=='l':
            a=spec[1];t=deg[g];j={(k,l):raw[a]*(t*d[a])**k*(t*int(a==i))**l/Q(factorial(k)*factorial(l)) for k in range(3) for l in range(2)}
        elif op=='s':
            j={}
            for k,c in spec[1]:j=add(j,sc(z[k],c))
        elif op=='m':j=mul(z[spec[1]],z[spec[2]])
        else:j=jp(z[spec[1]],spec[2])
        ck(j[0,0]==v[g],'actual_jet_gate_value');z.append(j)
    return sc(z[-1],factor)
def one(n,case):
    # z-point x=raw^3 so each leaf x^(1/3)=raw rational.
    raw=[Q(R.randrange(1,9),R.randrange(1,5)) for _ in range(n)]
    gates=[('l',i) for i in range(n)];v=raw[:];degree=[Q(1,3)]*n
    def new(s,val,t):gates.append(s);v.append(val);degree.append(t);return len(gates)-1
    def sumto(ids,target):
        rawcoef=[Q(R.randrange(1,8),R.randrange(1,6)) for _ in ids];scale=Q(target)/sum(a*v[i] for i,a in zip(ids,rawcoef));assert all(degree[i]==degree[ids[0]] for i in ids);return new(('s',tuple((i,c*scale) for i,c in zip(ids,rawcoef))),Q(target),degree[ids[0]])
    def mp(i,j):return new(('m',i,j),v[i]*v[j],degree[i]+degree[j])
    def pp(i,r):return new(('p',i,r),power(v[i],r),degree[i]*r)
    a=sumto(list(range(n)),4);b=sumto([a,*range(n)],9)
    c=pp(a,Q(3,2));d=pp(b,Q(3,2));e=sumto([c,d,c],8);f=pp(e,Q(4,3));g=mp(f,b);h=pp(e,Q(2));k=mp(mp(a,b),a);rt=sumto([g,h,k,g],R.randrange(1,7));assert degree[rt]==1
    G=len(gates);factor=Q(1,v[rt]);x=[a**3 for a in raw];val=Q(1)
    mm=[];CC=[];tr=[];sq=[];pairs=[]
    for i,sp in enumerate(gates):
        op=sp[0]
        if op=='l':m=[Q(int(j==sp[1])) for j in range(n)];C=out(m,m);T=[];S=[]
        elif op=='s':
            T=[(j,c*v[j]/v[i]) for j,c in sp[1]];S=T[:];m=[sum(w*mm[j][a] for j,w in T) for a in range(n)];C=[[sum(w*CC[j][a][b] for j,w in T) for b in range(n)] for a in range(n)]
        elif op=='m':
            j,k=sp[1:];a=degree[j]/degree[i];b=degree[k]/degree[i];T=[(j,a),(k,b)];S=[(j,a*a),(k,b*b)];m=[a*x+b*y for x,y in zip(mm[j],mm[k])];C=[[a*a*CC[j][u][v]+b*b*CC[k][u][v]+a*b*(mm[j][u]*mm[k][v]+mm[k][u]*mm[j][v]) for v in range(n)] for u in range(n)]
        else:
            j,r=sp[1:];T=[(j,Q(1))];S=[(j,1/r)];m=mm[j][:];C=[[CC[j][u][v]/r+(1-1/r)*m[u]*m[v] for v in range(n)] for u in range(n)]
        ck(sum(m)==1 and all(sum(C[u])==m[u] and all(c>=0 for c in C[u]) for u in range(n)),'actual_power_moment_nonnegative');mm.append(m);CC.append(C);tr.append(T);sq.append(S)
    for i in range(n):
        for j in range(n):
            d=[Q(int(k==j)) for k in range(n)];J=jet(gates,v,raw,degree,factor,i,d)
            ck(J[0,0]==val and J[0,1]==mm[rt][i] and J[1,0]==mm[rt][j],'actual_root_gradient')
            ck(J[1,1]==CC[rt][i][j],'actual_root_log_second_derivative')
        dr=[Q(R.randrange(0,6),7) for _ in range(n)];J=jet(gates,v,raw,degree,factor,i,dr);w0=J[0,1];w1=J[1,1];w2=J[2,1];P=[CC[rt][i][j]/w0 for j in range(n)];curv=2*w2/w0-(w1/w0)**2;V=sum(p*d*d for p,d in zip(P,dr))-sum(p*d for p,d in zip(P,dr))**2
        ck(sum(P)==1 and all(p>=0 for p in P),'actual_derivative_probability')
        ck(w1/w0==sum(p*d for p,d in zip(P,dr)),'actual_directional_gradient')
        ck(0<=curv<=V,'actual_directional_third_derivative_bound')
    q=[Q(0)]*G; q[rt]=1;diag=[Q(0)]*n
    for i in reversed(range(G)):
        sp=gates[i]
        if sp[0]=='l':diag[sp[1]]+=q[i]
        if sp[0]=='m':j,k=sp[1:];a,b=tr[i][0][1],tr[i][1][1];weight=q[i]*a*b;pairs.extend([(j,k,weight),(k,j,weight)])
        if sp[0]=='p':j,r=sp[1:];pairs.append((j,j,q[i]*(1-1/r)))
        for j,w in sq[i]:q[j]+=q[i]*w
    pairs=[p for p in pairs if p[2]];A=[[sum(w*mm[u][i]*mm[v][j] for u,v,w in pairs) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):ck(A[i][j]+(diag[i] if i==j else 0)==CC[rt][i][j] and A[i][j]==A[j][i],'actual_power_pair_recurrence')
    w=[Q(0)]*G
    for u,v,k in pairs:w[u]+=k
    for i in reversed(range(G)):
        for j,p in tr[i]:w[j]+=w[i]*p
    ground=n;sz=n+1;plus={};minus={}
    for i,sp in enumerate(gates):
        if sp[0]=='l':plus[i]=minus[i]=sp[1]
        elif w[i]:plus[i]=sz;minus[i]=sz+1;sz+=2
    ed=[]
    for i in reversed(range(G)):
        if w[i]:
            for j,p in tr[i]:
                if p:ed.extend([(plus[i],plus[j],w[i]*p),(minus[j],minus[i],w[i]*p)])
    for u,v,k in pairs:ed.extend([(minus[u],sz,k),(sz,plus[v],k)]);sz+=1
    bar=[Q(2,7)*(a+Q(1,n)) for a in x]
    for i,w in enumerate(bar):ed.extend([(i,ground,w),(ground,i,w)])
    L=mat(sz)
    for i,j,w in ed:L[i][i]+=w;L[i][j]-=w
    for i in range(sz):ck(sum(L[i])==0 and sum(row[i] for row in L)==0,'actual_power_eulerian_balance')
    for k in reversed(range(n+1,sz)):
        piv=L[k][k];ck(piv>0,'actual_power_schur_pivot')
        for i in range(k):
            if L[i][k]:
                w=L[i][k]/piv
                for j in range(k):
                    if L[k][j]:L[i][j]-=w*L[k][j]
        L.pop()
        for row in L:row.pop()
    for i in range(n):
        for j in range(n):ck(L[i][j]==(mm[rt][i]+bar[i] if i==j else 0)-CC[rt][i][j],'actual_power_physical_schur')
        ck(L[i][ground]==L[ground][i]==-bar[i],'actual_power_ground_edge')
for n in (2,3,4):
    for case in range(4):one(n,case)
print(json.dumps({'arithmetic':'literal rational two-direction Taylor jets, noninteger powers, exact Schur','cases':12,'checks':dict(sorted(checks.items())),'total':sum(checks.values())},sort_keys=True,indent=2))
