"""Deterministic binary-matroid separation for normalized common basis marginals."""
from fmm_a238_unimodular_factor_matroid_marginals import *
from scipy.sparse import hstack,identity,vstack

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=53);p.add_argument('--rounds',type=int,default=90);a=p.parse_args();start=time.monotonic()
 Z=json.loads(a.seed.read_bytes());T=[Z[k] for k in ('u','v','w')];r=len(T[0]);D=[len(v[0]) for v in T];L=math.lcm(*D);rng=np.random.default_rng(413314)
 W=[[sum((x&1)<<j for j,x in enumerate(v)) for v in U] for U in T];B=[set(basis(w,rng.permutation(r).tolist(),d) for j in range(90)) for w,d in zip(W,D)]
 rhs=np.array([L//d for d in D]+[0]*(2*r),dtype=np.int64);rown=len(rhs);I=vstack([csc_matrix((3,2*r)),identity(2*r,format='csc')],format='csc');R=[];end='unknown';out=None
 def matrix(B):
    m=0;I=[];J=[];V=[]
    for k,W in enumerate(B):
        for b in W:
            I.append(k);J.append(m);V.append(1)
            if k==0:
                for i in b:
                    I.extend([3+i,3+r+i]);J.extend([m,m]);V.extend([1,1])
            else:
                for i in b:I.append(3+(k-1)*r+i);J.append(m);V.append(-1)
            m+=1
    return csc_matrix((V,(I,J)),shape=(rown,m),dtype=np.int64)
 def weights(y):return [y[:r]+y[r:],-y[:r],-y[r:]]
 def best(w,k):return basis(W[k],sorted(range(r),key=lambda j:(-int(w[j]) if isinstance(w[j],(int,np.integer)) else -float(w[j]),j)),D[k])
 for i in range(a.rounds):
    if time.monotonic()-start>a.seconds:break
    S=[sorted(b) for b in B];A=matrix(S);Q=hstack([A,I,-I],format='csc');c=np.array([0]*A.shape[1]+[1]*(4*r),dtype=np.float64)
    LP=linprog(c,A_eq=Q,b_eq=rhs,bounds=(0,None),method='highs',options={'time_limit':4});
    if not LP.success:end=f'LP-{LP.status}';break
    y=LP.eqlin.marginals;z=y[3:];V=weights(z);old=[len(o) for o in B]
    R.append(dict(iteration=i,slack=float(LP.fun),basis_counts=old))
    if i%4==0:print(R[-1],flush=True)
    if LP.fun<1e-8:
        end='common numeric marginals located';t0=np.asarray(A.sum(axis=1)).ravel();X=hstack([A,t0.reshape((-1,1))],format='csc');c0=[0]*A.shape[1]+[-1]
        P=linprog(c0,A_eq=X,b_eq=rhs,bounds=(0,None),method='highs',options={'time_limit':5});
        if P.success and P.x[-1]>1e-8:
            K=exact_positive(X,rhs,float(P.x[-1]),P.x[:-1]);
            if K is not None:end='exact strictly positive common marginals';out=dict(bases=S,weights=list(map(str,K)),scale=L)
        break
    # An exact weighted-greedy separation certifies the whole base matroid, not only the sample.
    for scale in (10,100,1000,10000,100000,1000000):
        w=np.rint(z*scale).astype(np.int64);q=weights(w);D0=[best(v,k) for k,v in enumerate(q)];H=[int(sum(v[j] for j in e)) for v,e in zip(q,D0)];s=-sum((L//d)*t for d,t in zip(D,H))
        if s>0:
            end='proved disjoint common-marginal polytopes';out=dict(dual_first=w[:r].tolist(),dual_second=w[r:].tolist(),maximizing_bases=D0,exact_maxima=H,
                exact_strict_gap=s,weights_scale=scale,uniformization=L)
            break
    if out is not None:break
    for k,w in enumerate(V):
        D0=best(w,k);B[k].add(D0)
        # Adjacent optima and perturbations make each LP round informative, while all added bases are certified by binary independence.
        for ss in (0.00001,0.0001,0.0005,0.002,0.005,0.01):
            for _ in range(2):B[k].add(best(w+ss*rng.standard_normal(r),k))
    if old==[len(o) for o in B]:end='dual numerically stationary, no exact separation';break
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),field=2,finish=end,history=R,certificate=out,
    scope='Greedy best basis over complete represented binary matroids. Strict integer separating weights certify no common normalized base marginals; feasible weights are unrelated to ternary existence unless a separate valuation rigidity argument applies.'),q,indent=2);q.write('\n')
 print(dict(finish=end,steps=len(R),cert=out is not None),flush=True)
if __name__=='__main__':main()
