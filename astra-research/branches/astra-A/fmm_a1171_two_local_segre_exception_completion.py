"""Finite two-local exhaustion of the only two A1167 exceptional Segre residue classes.

All arithmetic in the lift and universal minor tests is exact. The quotient for
the minor test is L + U ⊗ v0 and the right factor has pivot fixed to 1.
"""
import argparse,json
from pathlib import Path
import numpy as np
import sympy as sp

p=argparse.ArgumentParser()
p.add_argument('--depth',type=int,default=10)
p.add_argument('--cap',type=int,default=100000)
p.add_argument('--tag',required=True)
a=p.parse_args()
assert 2<=a.depth<=16 and 10<=a.cap<=500000
M=1<<a.depth
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1167-two-local-pure-family-saturation.json'))
L=list(map(tuple,G['lattice_basis']))
d,e=map(len,F['fibres'][0]['center'])
n=d*e
def bits(b):
    while b:
        low=b&-b
        yield low.bit_length()-1
        b^=low
def b2(x):
    return sum(1<<j for j,t in enumerate(x) if int(t)&1)
def gf2(V):
    B={};K=[]
    for i,x in enumerate(V):
        y=1<<i
        while x:
            k=x.bit_length()-1
            if k not in B:
                B[k]=x,y
                break
            u,v=B[k];x^=u;y^=v
        if not x:K.append(y)
    return B,K
def cover(x,B):
    y=0
    while x:
        k=x.bit_length()-1
        if k not in B:return None
        u,v=B[k];x^=u;y^=v
    return y
def sat(V):
    V=tuple(map(tuple,V))
    A=sp.Matrix(V)
    J=tuple(A.T.rref()[1])
    S=[V[j] for j in J]
    steps=[]
    while True:
        B,K=gf2(map(b2,S))
        if not K:return S,tuple(sorted(B)),J,steps
        I=list(bits(K[0]));t=I[-1]
        z=tuple(sum(S[j][k]for j in I)for k in range(n))
        assert any(z)and not any(x%2 for x in z)
        S[t]=tuple(x//2 for x in z);steps.append(I)
        assert len(steps)<256
def odd_kernel(B,I):
    """Integer annihilator with full rank and full mod 2 rank (odd maximal minor)."""
    X=sp.Matrix(B).T
    Y=X[list(I),:]
    det=int(Y.det())
    assert det&1
    C=X*Y.inv()*det
    assert all(v.q==1 for v in C)
    N=[];outside=[j for j in range(n)if j not in I]
    for j in outside:
        r=[0]*n
        r[j]=det
        for k,w in zip(I,C[j,:]):r[k]=-int(w)
        N.append(r)
    assert sp.Matrix(N)*X==sp.zeros(len(N),X.cols)
    assert len(gf2(map(b2,N))[0])==n-X.cols
    return N,det
def diagval(A,p):
    """Pivot valuation profile by unit row/column elimination, then divide by 2."""
    B=np.array(A,dtype=np.int64,copy=True) % (1<<p)
    order=[]
    t=0
    while B.shape[1] and t<p:
        mod=1<<(p-t)
        h=np.argwhere(B%2==1)
        if not len(h):
            B//=2;t+=1
            continue
        i,j=h[0]
        if i:B[[i,0],:]=B[[0,i],:]
        if j:B[:,[j,0]]=B[:,[0,j]]
        v=pow(int(B[0,0]),-1,mod)
        B=(B[1:,1:] - ((B[1:,0]*v)%mod)[:,None]*B[0,1:][None,:])%mod
        order.append(t)
    return order
def outer(u,v):return np.outer(u,v).reshape(-1)
B,I,rows,steps=sat(L)
N0,det0=odd_kernel(B,I)
N=np.array([[x%M for x in row]for row in N0],dtype=np.int64).reshape(-1,d,e)
Nflat=N.reshape(-1,n)
def q2(u,v):
    return b2((Nflat@outer(u,v)) %2)
def mods(x,m):return tuple(int(t)%m for t in x)
out=[]
for atom in F['fibres']:
    if atom['bounded_exact_pure_families']:continue
    u0,v0=map(tuple,atom['center'])
    pu,pv=atom['pivots']
    assert abs(u0[pu])==abs(v0[pv])==1
    u0=tuple(t*u0[pu]for t in u0);v0=tuple(t*v0[pv]for t in v0)
    assert not any(sum(z*q for z,q in zip(R,outer(u0,v0))) for R in N0)
    pur=tuple(map(tuple,atom['left_pure_basis']))
    assert not atom['right_pure_basis']
    assert len(gf2(map(b2,pur))[0])==len(pur)
    for uu in pur:
        assert uu[pu]==0
        assert not any(sum(z*q for z,q in zip(R,outer(uu,v0))) for R in N0)
    # Quotient by the full fixed-right plane; kernel test on normalized right displacements.
    T=S=[*L]
    for j in range(d):T.append(tuple(int(t)for t in outer([int(i==j)for i in range(d)],v0)))
    C,J,J0,Ts=sat(T)
    Q0,det=odd_kernel(C,J)
    Q=np.array([[x%M for x in row]for row in Q0],dtype=np.int64).reshape(-1,d,e)
    ui=[i for i in range(d)if i!=pu];vi=[i for i in range(e)if i!=pv]
    u1=list(mods(u0,2));v1=list(mods(v0,2))
    E=list(1<<i for i in ui);H=list(1<<i for i in vi)
    X,Y=np.eye(d,dtype=np.int64),np.eye(e,dtype=np.int64)
    A,K=gf2([q2(X[i],v1)for i in ui]+[q2(u1,Y[i])for i in vi])
    assert len(K)==atom['full_tangent_dimension']
    Z=[0]
    for x in K:Z+=[x^y for y in Z]
    D=[(u1,v1)]
    history=[];terminals=[];completed=True
    for s in range(1,a.depth+1):
        m=1<<s
        f0=mods(v0,m)
        keep=[];cache={}
        dead=0;frozen=0;deferred=0;nonpure=0
        for u,v in D:
            u=tuple(u);v=tuple(v)
            vals=cache.get(u,None)
            if vals is None:
                mat=np.einsum('tij,i->tj',Q,np.array(u,dtype=np.int64),optimize=False)[:,vi] %m
                vals=tuple(diagval(mat,s))
                cache[u]=vals
            if len(vals)==len(vi):
                if v==f0:
                    terminals.append([s,u,'fixed-right',vals]);frozen+=1
                else:
                    terminals.append([s,u,'empty-right',vals]);dead+=1
                continue
            if s==a.depth:
                keep.append([u,v]);continue
            R=(Nflat@outer(u,v)) %(m*2)
            assert all(int(x)%m==0 for x in R)
            y=cover(b2(R//m),A)
            if y is None:
                terminals.append([s,u,v,'no-lift']);nonpure+=1
                continue
            for b in Z:
                c=b^y
                uu=list(u);vv=list(v)
                for j in bits(c):
                    if j<len(ui):uu[ui[j]]+=m
                    else:vv[vi[j-len(ui)]]+=m
                keep.append((uu,vv))
            if len(keep)>a.cap:
                completed=False
                break
        history.append(dict(depth=s,incoming=len(D),right_locked=frozen,wrong_right=dead,failed_lift=nonpure,outgoing=len(keep)))
        print(atom['residue'],history[-1],flush=True)
        D=keep
        if not D or not completed:break
    # Keep finite open states for later exact follow-ups.
    out.append(dict(residue=atom['residue'],center=[u0,v0],base_pivots=I,T_pivots=J,base_det=str(det0),
                    T_det=str(det),base_subbasis=rows,T_subbasis=J0,base_saturation=steps,T_saturation=Ts,
                    steps=history,terminals=terminals,remaining=D,complete=completed and not D))
assert len(out)==2
with Path(f'FMM-A1171-segre-exceptions-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('COMPLETE',all(q['complete'] for q in out),flush=True)
