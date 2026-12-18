"""Search common normalized basis marginals for the three exact factor lattices."""
import argparse,json,math,time
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import numpy as np
from flint import fmpz_mat
from scipy.sparse import coo_matrix,csc_matrix
from scipy.optimize import linprog

def rank2(A):
 B={}
 for x in A:
    while x:
        h=x.bit_length()-1
        if h not in B:B[h]=x;break
        x^=B[h]
 return len(B)

def basis(W,order,d):
 B={};s=[]
 for i in order:
    x=W[i]
    while x:
        h=x.bit_length()-1
        if h not in B:B[h]=x;s.append(i);break
        x^=B[h]
    if len(s)==d:break
 assert len(s)==d
 return tuple(sorted(s))

def exact_positive(A,b,T,x):
 q=F(T).limit_denominator(10000000); t=q/2
 D=A.shape[1]-1;c=np.zeros(D);M=A[:,:D];y=np.asarray(A[:,D].todense()).ravel();
 ans=linprog(c,A_eq=M,b_eq=b-float(t)*y,bounds=(0,None),method='highs',options={'time_limit':6});
 if not ans.success:return None
 I=[i for i,v in enumerate(ans.x) if v>1e-8];Q=M[:,I].tocsr();v=[int(x)*t.denominator-int(k)*t.numerator for x,k in zip(b,y)];
 B={};J=[];p0=65521
 for k in range(Q.shape[0]):
    z={int(Q.indices[i]):int(Q.data[i])%p0 for i in range(Q.indptr[k],Q.indptr[k+1]) if int(Q.data[i])%p0}
    while z:
        h=min(z);g=z[h]
        if h not in B:
           r=pow(g,-1,p0);B[h]={i:x*r%p0 for i,x in z.items()};J.append(k);break
        for i,w in B[h].items():
            c=(z.get(i,0)-g*w)%p0
            if c:z[i]=c
            elif i in z:del z[i]
 if len(J)!=len(I):return None
 C=fmpz_mat(Q[J,:].toarray().astype(int).tolist());V=fmpz_mat([[v[k]] for k in J]);x=C.solve(V);R=[F(int(x[j,0].numerator),int(x[j,0].denominator)*t.denominator) for j in range(len(I))]
 assert all(v>=0 for v in R)
 J0={i:t for i in range(D)}
 for i,q in zip(I,R):J0[i]+=q
 for i in range(M.shape[0]):
    Z0=M.getrow(i);z=sum(J0[int(j)]*int(v) for j,v in zip(Z0.indices,Z0.data));assert z==int(b[i])
 return list(J0.values())

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--bases',type=int,default=540);p.add_argument('--seed-value',type=int,default=725509);p.add_argument('--seconds',type=int,default=45);a=p.parse_args();start=time.monotonic()
 Z=json.loads(a.seed.read_bytes());T=[Z[k] for k in ('u','v','w')];r=len(T[0]);D=[len(v[0]) for v in T];L=math.lcm(*D);rng=np.random.default_rng(a.seed_value);F=[]
 for k,M in enumerate(T):
    W=[sum((x&1)<<j for j,x in enumerate(v)) for v in M];d=D[k];P=[];S=set();H=Counter();N=[]
    for i in range(4*a.bases):
        if time.monotonic()-start>a.seconds*(k+1)/3:break
        I=basis(W,rng.permutation(r).tolist(),d)
        if I in S:continue
        S.add(I);det=abs(int(fmpz_mat([M[j] for j in I]).det()));assert det%2
        H[det]+=1;N.append(I)
        if det==1:P.append(I)
        if len(P)>=a.bases:break
    print(dict(mode=k,bases=len(N),unimodular=len(P),mod_all_difference_rank=rank2(sum(1<<j for j in I)^sum(1<<j for j in N[0]) for I in N),
              unimodular_difference_rank=rank2(sum(1<<j for j in I)^sum(1<<j for j in P[0]) for I in P) if P else -1,det_counts=H.most_common(6)),flush=True)
    F.append((N,P,H))
 O=[]
 for name,ix in [('unimodular',1),('mod2',0)]:
    B=[s[ix] for s in F];J=[];K=[];V=[];c0=0
    for k,W in enumerate(B):
        for I in W:
            J.append(k);K.append(c0);V.append(1)
            if k==0:
                for i in I:
                    for h in range(2):J.append(3+h*r+i);K.append(c0);V.append(1)
            else:
                for i in I:J.append(3+(k-1)*r+i);K.append(c0);V.append(-1)
            c0+=1
    X=csc_matrix((V,(J,K)),shape=(3+2*r,c0));t=np.asarray(X.sum(axis=1)).ravel();
    from scipy.sparse import hstack
    Z0=hstack([X,t.reshape((-1,1))],format='csc');C=np.zeros(c0+1);C[-1]=-1;y=np.array([L//d for d in D]+[0]*(2*r),dtype=np.int64);
    q=linprog(C,A_eq=Z0,b_eq=y,bounds=(0,None),method='highs',options={'time_limit':8});
    P=None;det=None
    if q.success and q.x[-1]>1e-8:P=exact_positive(Z0,y,float(q.x[-1]),q.x[:-1])
    if P is not None:assert all(w>0 for w in P)
    W=dict(base_kind=name,base_counts=list(map(len,B)),status=int(q.status),numeric_t=float(q.x[-1]) if q.success else None,
           exact_positive_marginals=P is not None,mode_difference_ranks=[rank2(sum(1<<j for j in I)^sum(1<<j for j in K[0]) for I in K) if K else -1 for K in B]);
    if P is not None:W.update(bases=B,scaled_weights=list(map(str,P)),scale=L)
    O.append(W);print({k:v if not isinstance(v,list) else len(v) for k,v in W.items()},flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),results=O,scope='Positive common normalized marginals on finite factor-basis samples. If the differences span each full zero-sum subspace, a valuation-compatible rational gauge must have constant raw-factor minimum valuations per mode. Unimodular bases certify all primes; mod2 bases certify only p=2.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
