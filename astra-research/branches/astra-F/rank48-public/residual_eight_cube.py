#!/usr/bin/env python3
"""Exact 8×8×8 tissue left after freezing the 32 published integral products."""
from audit_integrality import *
from math import gcd
import sys

def integral_coords(rows):
    # Each input row is one factor; use row operations on their transpose.
    A=[]
    for f in rows:
        d=lcm(*(x.denominator for x in f));A.append([int(d*x) for x in f])
    B=list(map(list,zip(*A)));n=len(B);m=len(B[0])
    U=[[int(i==j) for j in range(n)] for i in range(n)]
    V=[r.copy() for r in U]
    r=0
    for j in range(m):
        inds=[i for i in range(r,n) if B[i][j]]
        if not inds:continue
        def swap(a,b):
            B[a],B[b]=B[b],B[a];U[a],U[b]=U[b],U[a]
            for k in range(n):V[k][a],V[k][b]=V[k][b],V[k][a]
        swap(r,inds[0])
        for i in inds[1:]:
            while B[i][j]:
                q=B[r][j]//B[i][j]
                B[r]=[a-q*b for a,b in zip(B[r],B[i])]
                U[r]=[a-q*b for a,b in zip(U[r],U[i])]
                for k in range(n):V[k][i]+=q*V[k][r]
                swap(r,i)
        r+=1
    assert all(not any(x) for x in B[r:])
    assert all(sum(a*b for a,b in zip(U[i],(V[k][j] for k in range(n))))==int(i==j) for i in range(n) for j in range(n))
    return r,U,V
def apply(U,f):
    return [sum(x*y for x,y in zip(row,f)) for row in U]
def sparse(T,q):
    N=q[0]*q[1]*q[2];W=[F(0)]*N
    for row in T:
        S=[[(i,x) for i,x in enumerate(f) if x] for f in row]
        for (i,u),(j,v),(k,w) in itertools.product(*S):W[(i*q[1]+j)*q[2]+k]+=u*v*w
    return W
def main(name):
    L,R,P=[read_sms(D/(name+'_'+x+'.sms')) for x in 'LRP']
    T=[[L[i],R[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
    assert counts(T)==Q
    G=json.loads((D/(name+'_fractionality_graph.json')).read_text());Z=G['independent_set'];S=[i for i in range(48) if i not in Z]
    frozen=[T[i] for i in Z];bad=[T[i] for i in S]
    for f in frozen:assert all(x.denominator==1 for x in sparse([f],(16,16,16)))
    C0=counts(bad);C1=counts(frozen)
    assert all(c.denominator==1 and c+f==t for c,f,t in zip(C0,C1,Q))
    gauges=[integral_coords([t[i] for t in bad]) for i in range(3)]
    Ns=tuple(x[0] for x in gauges);assert Ns==(8,8,8)
    C=[[] for _ in range(16)]
    for i,t in enumerate(bad):
        for j,f in enumerate(t):
            r,U,V=gauges[j];X=apply(U,f)
            assert not any(X[r:]);C[i].append(X[:r])
            assert apply(V,X)==f
    R=sparse(C,Ns);assert all(t.denominator==1 for t in R)
    out={'source':name,'frozen_ids':Z,'residual_ids':S,'dimensions':Ns,'residual':[int(x) for x in R],
         'residual_rational_rank16':[[[str(x) for x in f] for f in t] for t in C],
         'ambient_integer_retractions':[U[:r] for r,U,V in gauges],
         'ambient_integer_embeddings':[[x[:r] for x in V] for r,U,V in gauges],
         'frozen_tensor_factorization':[[[str(x) for x in f] for f in t] for t in frozen]}
    (D/(name+'_residual_8cube.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(name,'support cube',sum(bool(x) for x in R),'max abs',max(map(abs,R)),'odd',sum(int(x)%2 for x in R),'ambient support',sum(bool(v) for v in C0),flush=True)
    for m in range(3):
        q0=[list() for _ in range(8)]
        for idx,c in enumerate(R):
            a=(idx//64,idx//8%8,idx%8)
            q0[a[m]].append(c)
        print('axis',m,'slice norms',[[sum(bool(x) for x in r), sum(int(x)%2 for x in r)] for r in q0],flush=True)

if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
