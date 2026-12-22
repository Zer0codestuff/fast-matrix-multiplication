#!/usr/bin/env python3
'''One exterior dyad coset, exact closure and local-width witnesses on joint26.'''
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from fractions import Fraction as Q
import argparse,json,random,time
from fmm_a2171_joint_nonnative_cores_union import chart,embed
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2143_open_subtotal_compact_witnesses import coord
from fmm_a2018_KW25_binary_full_shell import tensor
from fmm_a2172_joint26_complete_binary_dyad_saturation import outer,segre
from fmm_a2027_KW_nonuniform_sections import nullspace,components
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a2035_KW_mixed_bank_152 import block_opt

def basis(L):
    p={}
    for X in L:
        y=X
        while y:
            h=y.bit_length()-1
            if h in p:y^=p[h]
            else:p[h]=y;break
    def red(v):
        for h in sorted(p,reverse=True):
            if v>>h&1:v^=p[h]
        return v
    return red

def opt(G,H,h,d,factor_limit,sat):
    a,b=(h+1)%3,(h+2)%3;A={k:[0]*len(G)for k in H}
    for i,T in enumerate(G):
        for t in T:A[t[a],t[b]][i]^=t[h]
    T=[];P=[]
    for (u,v),Y in A.items():
        q=[0]*3;q[a]=u;q[b]=v;q[h]=Y[0];T.append(q);P.append(Y)
    L=nullspace([outer(t[a],t[b],d[b])for t in T]);C=components(L,T);stats=[]
    for I,K in C:
        bi=min(range(len(G)),key=lambda i:sum(bool(P[j][i])for j in I))
        for j in I:T[j][h]=P[j][bi]
        b0=sum(bool(T[j][h])for j in I);p=solve(I,K,T,h,limit=factor_limit)
        if p is None and sat:p=block_opt(I,K,T,h,'sat',sat)
        stats.append([len(I),len(K),b0,sum(bool(T[j][h])for j in I),p])
    return [t for t in T if all(t)],stats

def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-per-axis',type=int,default=3000);p.add_argument('--sat',type=int,default=1);p.add_argument('--sum',action='store_true');p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2182)
    src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));assert src==Z[0]['source']==Z[1]['source'];F0=[[[Q(v.get(i,0))for i in range(36)]for v in t]for t in F];U=sorted(set(Z[0]['active']+Z[1]['active']));V=[[F0[i]for i in U]]
    for k,name in [(0,'FMM-A2166-alt23-scan0-r22-verified-Q.json'),(1,'FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json')]:
        V.append([F0[i]for i in U if i not in set(Z[k]['active'])]+embed(chart(name),Z[k]['bases']))
    P0=Path('FMM-A2177-scan0-landing0-r17-exact-10.json')
    if P0.exists():V.append([F0[i]for i in U if i not in set(Z[1]['active'])]+embed(chart(P0),Z[1]['bases']))
    def enc(v):
        assert all(x.denominator%2 for x in v)
        return sum((x.numerator&1)<<i for i,x in enumerate(v))
    M=[[tuple(map(enc,t))for t in T]for T in V];A=[coord([t[h]for t in M[0]])for h in range(3)];d=[k for f,k in A]
    G=[[[A[h][0](v[h])for h in range(3)]for v in T]for T in M];reft=tensor(G[0]);assert all(tensor(T)==reft for T in G)
    best=26;O=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3;X=sorted({(t[a],t[b])for S in G for t in S});H,n,Qd=segre(X,d[a],d[b]);H0=set(H);rr=basis([outer(x,y,d[b])for x,y in X]);rays=[sorted({u[i]for T in G for u in T})for i in (a,b)];extra={}
        S=[set(T)for T in rays]
        if Q0.sum:
            for T,K in zip(rays,S):K.update(x^y for x,y in combinations(T,2))
        S=list(map(sorted,S));J=product(*S);time_start=time.monotonic()
        for x,y in J:
            z=rr(outer(x,y,d[b]));
            if z:extra.setdefault(z,(x,y))
        print('axis',h,'E dyads',len(H),'exterior candidate cosets',len(extra),'sum mode',Q0.sum,flush=True)
        C=[];logged=[];cnt=0;centers=0;Eseg={outer(x,y,d[b])for x,y in H}|{0};T0=list(extra.items());rng.shuffle(T0)
        for z,(x,y) in T0[:Q0.max_per_axis]:
            if time.monotonic()-u>Q0.seconds:break
            J,n0,k=segre(X+[(x,y)],d[a],d[b]);D=set(J)-H0;cnt+=1
            if len(D)>1:
                L0=[outer(x0,y0,d[b])for x0,y0 in sorted(D)];u0=L0[0]
                P0=next((u0^s for s in Eseg if all((t^u0^s)in Eseg for t in L0)),None)
                if P0 is not None:centers+=1;continue
                C.append((len(D),x,y,sorted(D)));logged.append((len(D),x,y,sorted(D)))
        C.sort(reverse=True);sc=Counter(len(D)for _,_,_,D in C);print('axis',h,'closed cosets',cnt,'eliminated by common center',centers,'nontrivial',len(C),'extras histogram',sorted(sc.items()),flush=True)
        S0=[]
        for k,x,y,D in C:
            if time.monotonic()-u>Q0.seconds:break
            T,K=opt(G,H+D,h,d,8000,Q0.sat);v=len(T);assert tensor(T)==reft
            S0.append(dict(seed=[x,y],new=k,rank=v,stats=K));
            if v<best:
                best=v;print('verified joint smaller',best,h,x,y,k,flush=True);Path(f'FMM-A2182-{Q0.tag}-joint26-r{best}-candidate.json').write_text(json.dumps(dict(d=d,axis=h,active=U,terms=T,old=G[0]),separators=(',',':'))+'\n')
                break
        O.append(dict(axis=h,considered=cnt,central=centers,new=len(C),max_extras=C[0][0]if C else 0,tested=S0,source_span=len(H),candidate_cosets=len(extra),sampled_cosets=logged[:30]));
        if best<26:break
    Path(f'FMM-A2182-{Q0.tag}-joint26-one-exterior-result.json').write_text(json.dumps(dict(source=src,d=d,best=best,rows=O),separators=(',',':'))+'\n')
if __name__=='__main__':main()
