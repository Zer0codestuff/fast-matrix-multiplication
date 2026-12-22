#!/usr/bin/env python3
'''Complete binary Segre saturation of the new joint 26-product target banks.'''
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Q
import json,random
from fmm_a2171_joint_nonnative_cores_union import chart,embed
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2143_open_subtotal_compact_witnesses import coord
from fmm_a2018_KW25_binary_full_shell import tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
from fmm_a2027_KW_nonuniform_sections import nullspace,components
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a2035_KW_mixed_bank_152 import block_opt

def span(S):
    z=[0]
    for x in S:z.extend(t^x for t in z[:])
    return z

def outer(x,y,d):return sum(y<<(d*i)for i in inds(x))

def rev(x,d):return sum(1<<(d-1-i)for i in inds(x))

def segre(X,m,n):
    piv={};D=(1<<n)-1
    for a,b in X:
        x=outer(a,b,n)
        while x:
            h=(x&-x).bit_length()-1
            if h in piv:x^=piv[h]
            else:piv[h]=x;break
    R=[{k%n:v>>(n*i)for k,v in sorted(piv.items())if k//n==i}for i in range(m)];O=[];cnt=0
    def grow(j,V,z,u):
        if j==m:
            assert not z;O.append((u,V));return
        for i,v in enumerate((z,z^V)):
            while v&D:
                h=(v&-v).bit_length()-1
                if h not in R[j]:break
                v^=R[j][h]
            if not v&D:grow(j+1,V,v>>n,u^(i<<j))
    for j,L in enumerate(R):
        W=span(list(L.values()));cnt+=len(W)-1
        for w in W[1:]:grow(j+1,w&D,w>>n,1<<j)
    return O,cnt, [len(q)for q in R]

def main():
 src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));assert src==Z[0]['source']==Z[1]['source'];F0=[[[Q(v.get(i,0))for i in range(36)]for v in t]for t in F];U=sorted(set(Z[0]['active']+Z[1]['active']));V=[[F0[i]for i in U]]
 for k,name in [(0,'FMM-A2166-alt23-scan0-r22-verified-Q.json'),(1,'FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json')]:
    V.append([F0[i]for i in U if i not in set(Z[k]['active'])]+embed(chart(name),Z[k]['bases']))
 def enc(v):
    assert all(x.denominator%2 for x in v)
    return sum((x.numerator&1)<<i for i,x in enumerate(v))
 M=[[tuple(map(enc,t))for t in T]for T in V];A=[coord([t[h]for t in M[0]])for h in range(3)];d=[k for f,k in A]
 G=[[[A[h][0](v[h])for h in range(3)]for v in T]for T in M];assert all(tensor(T)==tensor(G[0])for T in G)
 best=26;O=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;X=sorted({(t[a],t[b])for S in G for t in S});H,n,Qd=segre(X,d[a],d[b]);Y,r,R=segre([(rev(b0,d[b]),rev(a0,d[a]))for a0,b0 in X],d[b],d[a]);assert set(H)=={(rev(b0,d[a]),rev(a0,d[b]))for a0,b0 in Y};print('segre',h,d,'explicit',len(X),'saturated',len(H),'rank',sum(Qd),'fwd/dual',n,r,flush=True)
    A0={}
    for u,v in H:A0[u,v]=[0]*len(G)
    for i,T in enumerate(G):
        for t in T:A0[t[a],t[b]][i]^=t[h]
    T=[];P=[]
    for (u,v),Y0 in A0.items():
        w=[0]*3;w[a]=u;w[b]=v;w[h]=Y0[0];T.append(w);P.append(Y0)
    L=nullspace([outer(t[a],t[b],d[b])for t in T]);C=components(L,T);stats=[]
    for I,K in C:
        i0=min(range(len(G)),key=lambda i:sum(bool(P[j][i])for j in I));
        for j in I:T[j][h]=P[j][i0]
        w0=sum(bool(T[j][h])for j in I);p=solve(I,K,T,h,limit=80000)
        if p is None:p=block_opt(I,K,T,h,'sat',6)
        stats.append([len(I),len(K),w0,sum(bool(T[j][h])for j in I),p])
    T0=[t for t in T if all(t)];assert tensor(T0)==tensor(G[0]);w=len(T0)
    row=dict(axis=h,native=len(X),envelope_dim=sum(Qd),segre=len(H),fwd_candidates=n,dual_candidates=r,rank=w,blocks=stats);O.append(row);print(row,flush=True)
    if w<best:
        best=w;Path(f'FMM-A2172-joint26-r{best}-candidate.json').write_text(json.dumps(dict(metadata=row,dims=d,terms=T0,old=G[0],active=U),separators=(',',':'))+'\n')
 Path('FMM-A2172-joint26-binary-dyad-saturation-result.json').write_text(json.dumps(dict(source=src,active=U,dims=d,best=best,rows=O),indent=2)+'\n')
if __name__=='__main__':main()
