#!/usr/bin/env python3
"""Complete rank-one-box reduction of all ternary GL8(Z) physical rebases of D1047."""
from row_primitive import *

def primitive(a):
    x=tuple(map(int,a));g=math.gcd(*x)
    return tuple(int(u//g)*(1 if next(u for u in x if u)>0 else -1)for u in x)
def rq(M):
    R={}
    for x in M:
        a=list(map(Fraction,map(int,x)))
        for j in sorted(R):
            if a[j]:u=a[j];a=[b-u*c for b,c in zip(a,R[j],strict=True)]
        j=next((k for k,u in enumerate(a)if u),None)
        if j is not None:
            v=a[j];R[j]=[u/v for u in a]
            if len(R)==8:return 8
    return len(R)

def inverse(M):
    a=[[*map(Fraction,map(int,x)),*[Fraction(i==j)for j in range(8)]]for i,x in enumerate(M)]
    for j in range(8):
        k=next(i for i in range(j,8)if a[i][j]);a[j],a[k]=a[k],a[j]
        v=a[j][j];a[j]=[x/v for x in a[j]]
        for k,r in enumerate(a):
            if k!=j:
                v=r[j];a[k]=[x-v*y for x,y in zip(r,a[j],strict=True)]
    return [x[8:] for x in a]
def exact_ray(A):
    i,j=np.argwhere(A!=0)[0];g=int(A[i,j])
    # Include every rank-one matrix verified over Z; no modular assumption.
    if not np.array_equal(g*A,A[:,j,None]*A[i,None,:]):return None
    x=primitive(A[:,j]);y=primitive(A[i,:])
    assert np.array_equal(np.outer(x,y),A)or np.array_equal(np.outer(x,y),-A)
    return x,y
def balls(L):
    L=sorted(L);q,tag=rank(L,65521);assert q==8
    basis=[L[j]for j in tag];Q=inverse(basis)
    den=math.lcm(*(x.denominator for y in Q for x in y))
    A=np.array([[int(x*den)for x in y]for y in Q],dtype=np.int64)
    assert np.array_equal(np.array(basis,dtype=np.int64)@A,den*np.eye(8,dtype=np.int64))
    assert 8*int(abs(A).max())<2**60
    raw=np.array(list(itertools.product((-1,0,1),repeat=8)),dtype=np.int64)
    Z=raw@A.T;Z=Z[np.all(Z%den==0,axis=1)]//den
    Z=Z[np.gcd.reduce(abs(Z),axis=1)==1]
    Z=Z[np.all(abs(Z@np.array(L,dtype=np.int64).T)<=1,axis=1)]
    Z=Z[np.take_along_axis(Z,np.argmax(Z!=0,axis=1)[:,None],axis=1).ravel()>0]
    return np.array(sorted(map(tuple,Z.tolist())),dtype=np.int64),dict(basis=basis,independent_mod65521=True,all_rankone_vectors=L)
def primitive_extension(X,A,Z):
    out=[]
    for v in X:
        W=(v@A)
        # A nonzero nonprimitive row cannot become ternary after an integral right basis.
        m=np.gcd.reduce(abs(W),axis=1)
        if np.all(m<=1):out.append(v)
    return np.array(out,dtype=np.int64).reshape(-1,8)
def basis8(A):
    r=[]
    for a in A:
        k=sum(int(x)%2<<i for i,x in enumerate(a))
        for b in sorted(r,reverse=True):k=min(k,k^b)
        if k:r.append(k)
        if len(r)==8:return True
    return False
def basis7(A):
    r=[]
    for a in A:
        k=sum(int(x)%2<<i for i,x in enumerate(a))
        for b in sorted(r,reverse=True):k=min(k,k^b)
        if k:r.append(k)
        if len(r)==7:return True
    return False
def main():
    n=8
    # Guard the source independently, full exact ordered coefficient identity.
    U=V[:,0].reshape(336,64); W=V[:,1].reshape(336,64); T=V[:,2].reshape(336,64)
    B=np.einsum('ti,tj,tk->ijk',U,W,T)
    E=np.zeros((64,64,64),dtype=np.int64)
    for i,j,k in itertools.product(range(8),repeat=3):E[8*i+j,8*j+k,8*i+k]=1
    assert np.array_equal(B,E)
    L=[set()for _ in range(3)];R=[set()for _ in range(3)]
    rr=[]
    for a,Z in enumerate(CY):
        ij=[]
        for t,A in enumerate(Z):
            q=exact_ray(A)
            if q is not None:
                x,y=q;L[a].add(x);R[(a+1)%3].add(y);ij.append(t)
        rr.append(ij)
    X=[];Y=[];boxes=[]
    for a,(L0,R0)in enumerate(zip(L,R,strict=True)):
        U,S=balls(L0);V0,T0=balls(R0)
        U1=primitive_extension(U,CY[a],None)
        V1=primitive_extension(V0,CY[(a-1)%3].transpose(0,2,1),None)
        S['candidates_rank_one']=U.tolist();T0['candidates_rank_one']=V0.tolist()
        S['candidates_primitive']=U1.tolist();T0['candidates_primitive']=V1.tolist()
        print('vertex',a,len(U),len(V0),'primitive',len(U1),len(V1),flush=True)
        X.append(U1);Y.append(V1);boxes.append([S,T0])
    # One row and one column must be compatible through *every* atom of their leg.
    B=[]
    for a in range(3):
        U=X[a];V0=Y[(a+1)%3]
        C=np.ones((len(U),len(V0)),dtype=bool)
        for A in CY[a]:C&=(abs(U@A@V0.T)<=1)
        B.append(C)
    T0=[np.ones(len(t),dtype=bool)for t in X]
    T1=[np.ones(len(t),dtype=bool)for t in Y]
    log=[]
    while True:
        old=[[*u]for u in T0+T1]
        for a in range(3):
            b=(a+1)%3
            # A row needs 8 compatible mod 2 independent columns in the next vertex,
            # and vice versa, since any usable lattice basis is unimodular.
            for i in np.flatnonzero(T0[a]):
                if not basis8(Y[b][B[a][i]&T1[b]]):T0[a][i]=0
            for j in np.flatnonzero(T1[b]):
                if not basis8(X[a][B[a][:,j]&T0[a]]):T1[b][j]=0
        for a in range(3):
            G=X[a]@Y[a].T
            for i in np.flatnonzero(T0[a]):
                r=G[i]
                if not np.any((abs(r)==1)&T1[a])or not basis7(Y[a][(r==0)&T1[a]]):T0[a][i]=0
            for j in np.flatnonzero(T1[a]):
                r=G[:,j]
                if not np.any((abs(r)==1)&T0[a])or not basis7(X[a][(r==0)&T0[a]]):T1[a][j]=0
        z=list(map(lambda x:int(x.sum()),T0+T1));log.append(z)
        print('passes',z,flush=True)
        if all(np.array_equal(a,b)for a,b in zip(old,T0+T1)):break
    R=dict(source_sha=P,zero_ordered_coefficients=int(B[0].ndim) if False else 262144,rank1_terms=rr,
            boxes=boxes,pass_counts=log,terminal_rows=[u[v].tolist()for u,v in zip(X,T0,strict=True)],
            terminal_columns=[u[v].tolist()for u,v in zip(Y,T1,strict=True)],
            left_basis_possible=[basis8(u[v])for u,v in zip(X,T0,strict=True)],
            right_basis_possible=[basis8(u[v])for u,v in zip(Y,T1,strict=True)])
    f=H/'gauge-complete.json';f.write_text(json.dumps(R,separators=(',',':'))+'\n')
    print(f,hashlib.sha256(f.read_bytes()).hexdigest(),R['left_basis_possible'],R['right_basis_possible'],flush=True)
if __name__=='__main__':main()
