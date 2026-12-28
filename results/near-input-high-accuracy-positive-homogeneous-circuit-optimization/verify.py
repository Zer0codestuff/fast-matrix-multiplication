#!/usr/bin/env python3
"""Exact literal DAG monomial moments and Eulerian terminal Schur checks."""
from fractions import Fraction as Q
from collections import Counter, defaultdict
import random,json
R=random.Random(74128391); checks=Counter()
def ck(b,k):
    assert b,k
    checks[k]+=1
def outer(a,b):return [[x*y for y in b] for x in a]
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def zeros(n):return [[Q(0) for _ in range(n)] for _ in range(n)]
def solve(A,b):
    z=[list(row)+[v] for row,v in zip(A,b)]; n=len(b)
    for i in range(n):
        pivot=next(j for j in range(i,n) if z[j][i]); z[i],z[pivot]=z[pivot],z[i]; t=z[i][i];z[i]=[a/t for a in z[i]]
        for j in range(n):
            if i!=j:
                t=z[j][i]
                if t:z[j]=[a-t*b for a,b in zip(z[j],z[i])]
    return [row[-1] for row in z]
def make_poly(n,gates):
    pp=[]; degrees=[]
    for k,g in enumerate(gates):
        op=g[0]
        if op=='l':
            p={tuple(int(i==g[1]) for i in range(n)):Q(1)}; t=1
        elif op=='s':
            p=defaultdict(Q); t=degrees[g[1][0][0]]
            for i,c in g[1]:
                assert degrees[i]==t
                for a,w in pp[i].items():p[a]+=c*w
        else:
            u,v=g[1:]; t=degrees[u]+degrees[v]; p=defaultdict(Q)
            for a,x in pp[u].items():
                for b,y in pp[v].items():p[tuple(i+j for i,j in zip(a,b))]+=x*y
        pp.append(dict(p));degrees.append(t)
    return pp,degrees

def one(n,gates,tau):
    p,dd=make_poly(n,gates); G=len(gates); rt=G-1; t=[Q(R.randrange(1,5),R.randrange(1,4)) for i in range(n)]; x=[u**(dd[rt]*tau.denominator) for u in t];
    # tau is 1 or 1/2, so raw circuit variable is x_i^(tau/rootDegree)=t_i.
    val=[]; m=[]; C=[]; tr=[]; sq=[]; crosses=[]
    for g,spec in enumerate(gates):
        op=spec[0]
        if op=='l':vv=t[spec[1]]; mm=[Q(int(i==spec[1])) for i in range(n)]; CC=outer(mm,mm); P=[]; S=[]
        elif op=='s':
            vv=sum(c*val[u] for u,c in spec[1]); P=[(u,c*val[u]/vv) for u,c in spec[1]]; S=P[:]; mm=[sum(a*m[u][i] for u,a in P) for i in range(n)]; CC=[[sum(a*C[u][i][j] for u,a in P) for j in range(n)] for i in range(n)]
        else:
            u,v=spec[1:]; vv=val[u]*val[v];a=Q(dd[u],dd[g]);b=Q(dd[v],dd[g]);P=[(u,a),(v,b)];S=[(u,a*a),(v,b*b)];mm=[a*m[u][i]+b*m[v][i] for i in range(n)];CC=[[a*a*C[u][i][j]+b*b*C[v][i][j]+a*b*(m[u][i]*m[v][j]+m[v][i]*m[u][j]) for j in range(n)] for i in range(n)]
        raw=[]
        for e,w in p[g].items():
            wv=w
            for u,a in zip(t,e):wv*=u**a
            raw.append((e,wv))
        ck(sum(wv for _,wv in raw)==vv,'actual_circuit_value')
        for i in range(n):
            ck(mm[i]==sum(wv*Q(e[i],dd[g])/vv for e,wv in raw),'actual_monomial_mean')
            for j in range(n):ck(CC[i][j]==sum(wv*Q(e[i]*e[j],dd[g]**2)/vv for e,wv in raw),'actual_monomial_second_moment')
        ck(sum(mm)==1 and all(v>=0 for v in mm),'probability'); val.append(vv);m.append(mm);C.append(CC);tr.append(P);sq.append(S)
    f=(val[rt]/sum(p[rt].values()))**tau.denominator
    q=[Q(0)]*G;q[rt]=1;pairs=[]; diag=[Q(0)]*n
    for g in range(G-1,-1,-1):
        spec=gates[g]
        if spec[0]=='l':diag[spec[1]]+=q[g]
        if spec[0]=='p':
            u,v=spec[1:]; a,b=tr[g][0][1],tr[g][1][1]; k=f*tau*q[g]*a*b
            if k:pairs.extend([(u,v,k),(v,u,k)])
        for u,w in sq[g]:q[u]+=q[g]*w
    if tau<1:pairs.append((rt,rt,f*(1-tau)))
    A=[[sum(k*m[u][i]*m[v][j] for u,v,k in pairs) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            ck(A[i][j]+ (f*tau*diag[i] if i==j else 0)==f*((1-tau)*m[rt][i]*m[rt][j]+tau*C[rt][i][j]),'actual_reverse_cross_decomposition')
            ck(A[i][j]==A[j][i],'physical_adjacency_symmetric')
    c=[Q(0)]*G;w=[Q(0)]*G;c2=[Q(0)]*G
    for u,v,k in pairs:c[u]+=k;c2[v]+=k
    ck(c==c2,'pair_injection_balance');w=c[:]
    for g in reversed(range(G)):
        for h,a in tr[g]:w[h]+=w[g]*a
    ground=n;sz=n+1;plus={};minus={}
    for g,spec in enumerate(gates):
        if spec[0]=='l':plus[g]=minus[g]=spec[1]
        elif w[g]:plus[g]=sz;minus[g]=sz+1;sz+=2
    edges=[]
    for g in reversed(range(G)):
        if w[g]:
            for h,a in tr[g]:
                if a:edges.extend([(plus[g],plus[h],w[g]*a),(minus[h],minus[g],w[g]*a)])
    for u,v,k in pairs:
        edges.extend([(minus[u],sz,k),(sz,plus[v],k)]);sz+=1
    mu=Q(R.randrange(1,8),R.randrange(1,7));bar=[mu*(a+Q(1,n)) for a in x]
    for i,b in enumerate(bar):edges.extend([(i,ground,b),(ground,i,b)])
    L=zeros(sz);incoming=[Q(0)]*sz;outgoing=incoming[:];out=[[] for _ in range(sz)]
    for i,j,wg in edges:
        ck(wg>0,'positive_literal_arc');L[i][i]+=wg;L[i][j]-=wg;incoming[j]+=wg;outgoing[i]+=wg;out[i].append((j,wg))
    for i in range(sz):ck(incoming[i]==outgoing[i] and sum(L[i])==0 and sum(row[i] for row in L)==0,'actual_eulerian_balance')
    S=[row[:] for row in L]
    for k in reversed(range(n+1,sz)):
        piv=S[k][k];ck(piv>0,'actual_internal_pivot')
        # Avoid dense products when arcs absent.
        for i in range(k):
            if S[i][k]:
                v=S[i][k]/piv
                for j in range(k):
                    if S[k][j]:S[i][j]-=v*S[k][j]
        S.pop()
        for row in S:row.pop()
    D=[[(-A[i][j] if i!=j else sum(A[i])-A[i][i]+bar[i]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):ck(S[i][j]==D[i][j],'actual_terminal_schur')
        ck(S[i][ground]==S[ground][i]==-bar[i],'actual_ground_edges')
    ck(S[ground][ground]==sum(bar),'actual_ground_diagonal')
    b=[Q(R.randrange(-4,5),R.randrange(1,5)) for _ in range(n)];h=solve(D,b);H={i:h[i] for i in range(n)};H[ground]=Q(0);active=set()
    def extension(i):
        if i in H:return H[i]
        assert i not in active;active.add(i)
        H[i]=sum(w*extension(j) for j,w in out[i])/outgoing[i];active.remove(i);return H[i]
    H=[extension(i) for i in range(sz)];rhs=b+[-sum(b)]+[Q(0)]*(sz-n-1)
    ck(mv(L,H)==rhs,'actual_grounded_full_solution');ck(dot(h,mv(D,h))==dot(H,mv(L,H))==sum(w*(H[i]-H[j])**2/2 for i,j,w in edges),'actual_sym_energy_identity')
    e=[Q(R.randrange(-3,4),5) for i in range(sz)];e[ground]=0
    ck(sum(w*(e[i]-e[j])**2/2 for i,j,w in edges)>=mu/Q(n)*0+mu*Q(1,n)*sum(e[i]**2 for i in range(n)),'ground_energy_error_guard')

for n in (2,3,4):
    for repeat in range(10):
        gates=[('l',i) for i in range(n)]
        def add(*inds):gates.append(('s',tuple((i,Q(R.randrange(1,5),R.randrange(1,5))) for i in inds)));return len(gates)-1
        def prod(u,v):gates.append(('p',u,v));return len(gates)-1
        a=add(*range(n));b=add(*reversed(range(n)));c=add(a,b,repeat%n)
        d=prod(a,b);e=prod(c,c);f=add(d,e);g=prod(f,d);h=prod(e,e);root=add(g,h,g)
        one(n,gates,Q(1) if repeat%2==0 else Q(1,2))
print(json.dumps({'arithmetic':'exact rational fractions, literal polynomial and physical Schur','cases':30,'checks':dict(sorted(checks.items())),'total':sum(checks.values())},sort_keys=True,indent=2))
