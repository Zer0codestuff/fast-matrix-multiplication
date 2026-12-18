"""Strengthen exact marginal valuation rigidity from p=2 to all primes using unimodular bases."""
from fmm_a240_factor_matroid_column_generation import *

def improve(M,W,I):
 d=len(I);M0=np.array(M,dtype=np.int64);J=list(I);B=fmpz_mat([M[j] for j in J]);assert abs(int(B.det()))==1
 X=B.transpose().solve(fmpz_mat(M0.T.tolist()));C0=[[int(X[j,i].numerator) for j in range(d)] for i in range(len(M))];
 if max(abs(x) for a in C0 for x in a)>10**7:return tuple(sorted(J))
 C=np.array(C0,dtype=np.int64);assert np.array_equal(C@M0[J],M0)
 for t in range(90):
    z=np.where(np.abs(C)==1,W.reshape(-1,1)-W[J],-1000.0);h,k=np.unravel_index(int(np.argmax(z)),z.shape)
    if z[h,k]<1e-8:break
    q=C[h].copy();c0=q[k];v=C[:,k].copy()*c0;assert abs(c0)==1
    C-=v.reshape(-1,1)*q;C[:,k]=v;J[k]=int(h)
    if np.max(np.abs(C))>10**7:break
 assert abs(int(fmpz_mat([M[j] for j in J]).det()))==1
 return tuple(sorted(J))

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('mod2',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=58);p.add_argument('--rounds',type=int,default=90);a=p.parse_args();start=time.monotonic()
 Z=json.loads(a.seed.read_bytes());T=[Z[k] for k in ('u','v','w')];r=len(T[0]);D=[len(v[0]) for v in T];L=math.lcm(*D);rng=np.random.default_rng(413314)
 W=[[sum((x&1)<<j for j,x in enumerate(v)) for v in U] for U in T];P=json.loads(a.mod2.read_bytes())['certificate'];K=P['bases'];B=[set() for _ in range(3)];Seen={};
 def det_one(k,I):
    x=k,I
    if x not in Seen:Seen[x]=abs(int(fmpz_mat([T[k][i] for i in I]).det()))==1
    return Seen[x]
 for k in range(3):
    for I in K[k]:
        I=tuple(I)
        if det_one(k,I):B[k].add(I)
    for j in range(160):
        I=basis(W[k],rng.permutation(r).tolist(),D[k])
        if det_one(k,I):B[k].add(I)
 rhs=np.array([L//d for d in D]+[0]*(2*r),dtype=np.int64);rown=len(rhs);I=vstack([csc_matrix((3,2*r)),identity(2*r,format='csc')],format='csc');R=[];end='unknown';out=None
 def matrix(B):
    m=0;I=[];J=[];V=[]
    for k,W in enumerate(B):
        for b in W:
            I.append(k);J.append(m);V.append(1)
            if k==0:
                for i in b:
                    for h in range(2):I.append(3+h*r+i);J.append(m);V.append(1)
            else:
                for i in b:I.append(3+(k-1)*r+i);J.append(m);V.append(-1)
            m+=1
    return csc_matrix((V,(I,J)),shape=(rown,m),dtype=np.int64)
 for i in range(a.rounds):
    if time.monotonic()-start>a.seconds:break
    S=[sorted(b) for b in B];A=matrix(S);Q=hstack([A,I,-I],format='csc');c=np.array([0]*A.shape[1]+[1]*(4*r),dtype=np.float64)
    LP=linprog(c,A_eq=Q,b_eq=rhs,bounds=(0,None),method='highs',options={'time_limit':4});
    if not LP.success:end=f'LP-{LP.status}';break
    y=LP.eqlin.marginals;z=y[3:];V=[z[:r]+z[r:],-z[:r],-z[r:]];old=[len(o) for o in B]
    R.append(dict(iteration=i,slack=float(LP.fun),basis_counts=old))
    if i%4==0:print(R[-1],flush=True)
    if LP.fun<1e-8:
        end='common numeric marginals located';t0=np.asarray(A.sum(axis=1)).ravel();X=hstack([A,t0.reshape((-1,1))],format='csc');c0=[0]*A.shape[1]+[-1]
        P=linprog(c0,A_eq=X,b_eq=rhs,bounds=(0,None),method='highs',options={'time_limit':6});
        if P.success and P.x[-1]>1e-8:
            F0=exact_positive(X,rhs,float(P.x[-1]),P.x[:-1]);
            if F0 is not None:end='exact strictly positive common unimodular marginals';out=dict(bases=S,weights=list(map(str,F0)),scale=L)
        break
    for k,w in enumerate(V):
        for s in (0,0.00001,0.0001,0.001,0.005,0.01,0.025,0.05,0.075,0.1,0.15,0.25):
           for j in range(3):
             ww=w+s*rng.standard_normal(r);C=basis(W[k],sorted(range(r),key=lambda j:-ww[j]),D[k]);
             if det_one(k,C):B[k].add(C)
        G=sorted(S[k],key=lambda t:-sum(w[j] for j in t))[:3]
        for t in G[:2]:B[k].add(improve(T[k],w,t))
        if time.monotonic()-start>a.seconds:break
    if old==[len(o) for o in B]:end='no new candidate bases';break
 if out:
     K0=[]
     for k,C in enumerate(out['bases']):
        b=sum(1<<j for j in C[0]);K0.extend((b^sum(1<<j for j in x))<<(k*r) for x in C[1:]);
     K0.extend((1<<j)|(1<<(j+r))|(1<<(j+2*r)) for j in range(r));out['simultaneous_valuation_constraint_rank_mod2']=rank2(K0)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),finish=end,history=R,certificate=out,
    scope='All selected bases are independently verified determinant +/-1. Positive exact common normalized marginals and simultaneous constraint rank 3r-2 force each mode to have constant term valuations for every prime, for any rational gauge with integral primitive outputs after term-wise scalings.'),q,indent=2);q.write('\n')
 print(dict(finish=end,steps=len(R),cert=out is not None,rank=out and out['simultaneous_valuation_constraint_rank_mod2']),flush=True)
if __name__=='__main__':main()
