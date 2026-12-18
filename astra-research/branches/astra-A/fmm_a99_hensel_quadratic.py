"""All-gauge-fixed rank-witness lift obstruction from the first quadratic Hensel carry."""
from fmm_a97_atom11_hensel import *
from itertools import combinations_with_replacement
from dataclasses import dataclass

def equations(R,A):
    ds=A.shape;s=sum(ds);r=len(R);M=jacob(R,ds);cols=[]
    for i,t in enumerate(R):
       k=0
       for j,v in enumerate(t):
          h=next(z for z,x in enumerate(v) if x)
          if j<2:assert v[h]==1
          cols.extend(i*s+k+x for x in range(len(v)) if j==2 or x!=h);k+=len(v)
    J=M[:,cols]
    B,G,I,H=echelon(J);n=len(cols);rank=len(I)
    D=(A-tensor_v(R)).reshape(-1);assert np.all(D%3==0)
    z=G@(D//3%3)%3
    if np.any(z[rank:]):return None,dict(stage='linear',rank=rank)
    w=np.zeros(n,dtype=np.int64);w[I]=z[:rank]
    X=np.concatenate([x for t in R for x in t])
    S=X.copy();S[cols]+=3*w
    C=np.zeros((len(H),len(S)),dtype=np.int64);C[:,cols]=H
    h=len(H);bound=np.cumsum([0]+list(ds)*r)
    def split(S0):
        return [tuple(S0[bound[i]:bound[i+1]] for i in range(j,j+3)) for j in range(0,len(bound)-1,3)]
    def f(z):
        W=split(S+3*z@C);b=(A-tensor_v(W)).reshape(-1)
        assert np.all(b%9==0)
        return G[rank:]@(b//9%3)%3
    def reconstruct(z,extra):
        W=S+3*z@C;W[cols]+=9*extra
        P=split(center(W,27))
        assert np.array_equal(tensor_v(P)%27,A%27)
        return P
    z0=np.zeros(h,dtype=np.int64);a0=f(z0)
    L=np.zeros((len(a0),h),dtype=np.int64)
    Q=np.zeros((len(a0),h,h),dtype=np.int64)
    F=[]
    for i,e in enumerate(np.eye(h,dtype=np.int64)):
        p,q=f(e),f(2*e)
        L[:,i]=2*(p-q)%3;Q[:,i,i]=(p-a0-L[:,i])%3
        F.append(p)
    for i,j in combinations(range(h),2):
        v=z0.copy();v[i]=v[j]=1
        Q[:,i,j]=(f(v)-F[i]-F[j]+a0)%3
    for _ in range(66):
       x=np.random.default_rng(55019+_).integers(0,3,size=h)
       assert np.array_equal((a0+L@x+np.einsum('ijk,j,k->i',Q,x,x))%3,f(x))
    return (a0,L,Q),dict(stage='quadratic',gauged_jacobian_shape=list(J.shape),rank=rank,free=h,
                          obstructions=len(a0),f=f,solution_for=lambda x: H)

def restrict(F,x,E):
    a,B,C=F
    y=(a+B@x+np.einsum('ijk,j,k->i',C,x,x))%3
    A=(B+np.einsum('ijk,k->ij',C,x)+np.einsum('ijk,j->ik',C,x))@E%3
    Q=np.einsum('ijk,jv,kw->ivw',C,E,E)%3
    i,j=np.tril_indices(E.shape[1],-1)
    Q[:,j,i]=(Q[:,j,i]+Q[:,i,j])%3;Q[:,i,j]=0
    return y,A,Q

def elim_linear(F):
    c,L,Q=F;q,h=L.shape
    u,v=np.triu_indices(h)
    A,G,I,_=echelon(Q[:,u,v]);r=len(I)
    P=G[r:]
    E=P@L%3;y=(-P@c)%3
    A,G,I,H=echelon(E);r=len(I);t=G@y%3
    if np.any(t[r:]):return None,dict(free=h,linear_rank=r,contradiction=True)
    z=np.zeros(h,dtype=np.int64);z[I]=t[:r]
    return (z,H.T),dict(free=h,linear_rank=r,contradiction=False)

def reduce_linear(F):
    n=F[1].shape[1];m=np.eye(n,dtype=np.int64);s=np.zeros(n,dtype=np.int64);log=[]
    while True:
       D,x=elim_linear(F);log.append(x)
       if D is None:return None,s,m,log
       z,E=D
       if E.shape[1]==F[1].shape[1]:return F,s,m,log
       F=restrict(F,z,E);s=(s+m@z)%3;m=m@E%3

def monomials(d,k):
    return [t for u in range(k+1) for t in combinations_with_replacement(range(d),u) if not any(t[j]==t[j+2] for j in range(len(t)-2))]
def macaulay(F,degree):
    a,L,Q=F;q,h=L.shape
    keys=monomials(h,degree);ix={m:i for i,m in enumerate(keys)}
    B=np.concatenate([a[:,None],L,Q[:,np.triu_indices(h)[0],np.triu_indices(h)[1]]],axis=1)
    small=monomials(h,2);assert len(small)==B.shape[1]
    mul0=monomials(h,degree-2);A=np.zeros((len(mul0)*q,len(keys)),dtype=np.int64)
    for i,p in enumerate(mul0):
       where=slice(i*q,(i+1)*q)
       for z,m in enumerate(small):
          C=Counter(p+m)
          t=tuple(u for u,N in sorted(C.items()) for _ in range((N-1)%2+1))
          A[where,ix[t]]=(A[where,ix[t]]+B[:,z])%3
    # Place high-degree monomials first. Row elimination produces all
    # derived linear equations without creating more quotient unknowns.
    order=[*range(h+1,len(keys)),*range(1,h+1),0];W=A[:,order]
    n,m=W.shape;r=0
    for j in range(len(keys)-h-1):
       z=np.flatnonzero(W[r:,j])
       if not len(z):continue
       k=r+int(z[0]);W[[r,k]]=W[[k,r]]
       if W[r,j]==2:W[r,j:]=2*W[r,j:]%3
       v=W[r+1:,j:j+1]
       W[r+1:,j:]=(W[r+1:,j:]-v*W[r:r+1,j:])%3
       r+=1
       if r==n:break
    P=W[r:,-1]
    U=W[r:,-h-1:-1]
    good=np.any(W[r:,-h-1:],axis=1)
    U=U[good];P=P[good]
    return (np.concatenate([a,P]),np.concatenate([L,U]),np.concatenate([Q,np.zeros((len(P),h,h),dtype=np.int64)])),dict(degree=degree,rows=n,cols=m,linear_equations=len(P))

def main():
  import sys
  src,pr,wit,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  # The C++ walk writes canonical U,V gauges so the first nonzero in each equals 1.
  A=np.asarray(A,dtype=np.int64)
  F,info=equations(R,A);info['terms']=len(R)
  if F is not None:
     verifier=info.pop('f');info.pop('solution_for')
     G,z,E,L=reduce_linear(F);steps=[dict(stage='pure_linear',log=L)]
     from math import prod
     if G is not None and G[1].shape[1]>10:
        G,log=macaulay(G,3);G,f,H,ls=reduce_linear(G)
        z=(z+E@f)%3;E=E@H%3
        steps.append(dict(stage='macaulay_3',log=log,linear=ls))
     info['eliminations']=steps
     if G is None:info['all_mod9_lifts_fail_mod27']=True
     else:
       n=G[1].shape[1];info['remaining_free']=n
       if n<=11:
          a0,J,Q=G;pass0=[];g=product(range(3),repeat=n);ct=0
          while X:=list(islice(g,1024)):
             W=np.asarray(X,dtype=np.int64).reshape(-1,n)
             q=(a0[None]+W@J.T+np.einsum('ijk,pj,pk->pi',Q,W,W))%3
             L=np.flatnonzero(np.all(q==0,axis=1))
             for i in L:
                zz=(z+E@W[i])%3
                assert not np.any(verifier(zz));pass0.append(zz.tolist())
             ct+=len(W)
          info['all_mod9_lifts_fail_mod27']=not bool(pass0)
          info['remaining_examined']=ct;info['mod27_compatible_classes']=pass0
  with out.open('x') as q:json.dump(info,q,indent=2);q.write('\n')
  print(info,flush=True)
if __name__=='__main__':main()
