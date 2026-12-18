#!/usr/bin/env python3
"""Find small subsets whose projected tensor might admit a one-product reduction."""
import itertools,json,random
from collections import Counter
from pathlib import Path
import numpy as np


def rank_pivots(X,p):
    X=np.array(X,dtype=np.int64)%p;n,m=X.shape;t=0;cols=[]
    for i in range(m):
        rows=np.flatnonzero(X[t:,i]);
        if not len(rows):continue
        j=t+int(rows[0]);X[[j,t]]=X[[t,j]]
        X[t]=(X[t]*pow(int(X[t,i]),-1,p))%p
        if t+1<n:X[t+1:]=(X[t+1:]-X[t+1:,i,None]*X[t])%p
        t+=1;cols.append(i)
        if t==n:break
    return cols


def matinv(A,p):
    n=len(A);X=np.concatenate((A%p,np.eye(n,dtype=np.int64)),axis=1)
    for i in range(n):
        poss=np.flatnonzero(X[i:,i]);
        if not len(poss):return None
        j=i+int(poss[0]);X[[i,j]]=X[[j,i]]
        X[i]=(X[i]*pow(int(X[i,i]),-1,p))%p
        vals=X[:,i].copy();vals[i]=0;X=(X-vals[:,None]*X[i])%p
    return X[:,n:]


def circuits(T,m):
    A=[v[m] for v in T];pivots={}
    for i,j in itertools.combinations(range(len(A)),2):
        a,b=A[i],A[j];piv=None
        for u in range(len(a)):
            if not (a[u] or b[u]):continue
            v=next((v for v in range(u+1,len(a)) if a[u]*b[v]!=a[v]*b[u]),None)
            if v is not None:piv=(u,v);break
        pivots[(i,j)]=piv
    pairs={t for t,p in pivots.items() if p is None};L=sorted(pairs)
    for (i,j),piv in pivots.items():
        if piv is None:continue
        a,b=A[i],A[j];u,v=piv;D=a[u]*b[v]-a[v]*b[u]
        for k in range(j+1,len(A)):
            if (i,k) in pairs or (j,k) in pairs:continue
            c=A[k];x=c[u]*b[v]-c[v]*b[u];y=a[u]*c[v]-a[v]*c[u]
            if all(x*r+y*s==D*t for r,s,t in zip(a,b,c)):L.append((i,j,k))
    return L


def judge(T,S,p,rng):
    U=[np.array([T[t][i] for t in S]) for i in range(3)]
    D=[rank_pivots(x,p) for x in U];r=len(S)-1
    found=[]
    for k in range(3):
        i,j=(k+1)%3,(k+2)%3
        if len(D[i])!=r or len(D[j])!=r:continue
        A=U[i][:,D[i]];B=U[j][:,D[j]]
        Bs=np.array([A.T@(U[k][:,b,None]*B)%p for b in D[k]])
        cand=[]
        for l in range(len(Bs)):
            x=np.zeros(len(Bs),dtype=np.int64);x[l]=1;cand.append(x)
        cand.extend(np.array([rng.randrange(p) for _ in Bs]) for h in range(20))
        for coeff in cand:
            B0=np.einsum('i,ijk->jk',coeff,Bs)%p;inv=matinv(B0,p)
            if inv is None:continue
            Cs=[A@inv%p for A in Bs]
            bad=None
            for u,v in itertools.combinations(range(len(Cs)),2):
                delta=(Cs[u]@Cs[v]-Cs[v]@Cs[u])%p
                if delta.any():
                    xy=np.argwhere(delta)[0];bad=(u,v,tuple(map(int,xy)),int(delta[tuple(xy)]));break
            if bad is not None:
                return {'verdict':'noncommuting','prime':p,'slice_axis':k,'projected_columns':D,'invertible_comb':list(map(int,coeff)),'commutator_entry':bad}
            found.append((k,D,list(map(int,coeff))))
            break
    return {'verdict':'commuting' if found else 'no_full_two_axes','details':found,'ranks':[len(x) for x in D]}


def main():
    T=json.loads(Path('at50_integer_factors.json').read_text())['terms'];Cs=[circuits(T,m) for m in range(3)]
    print('circuit_counts',list(map(len,Cs)),flush=True)
    sets={tuple(sorted(set.union(set(a),set(b),set(c)))) for a,b,c in itertools.product(*Cs)}
    rng=random.Random(3241);result=[]
    for S in sorted(sets,key=lambda x:(len(x),x)):
        if len(S)>7:continue
        v=judge(T,S,101,rng)
        if v['verdict']=='commuting':
            u=judge(T,S,103,rng)
            if u['verdict']=='noncommuting':v=u
        result.append({'ids':S,'size':len(S),**v})
    print(Counter((s['size'],s['verdict']) for s in result),flush=True)
    print('interesting',[s for s in result if s['verdict']=='commuting'][:12],flush=True)
    Path('at50_local_subset_judgments.json').write_text(json.dumps({'candidate_generation':'union of one exact circuit size 2 or 3 per mode; size <=7','records':result},indent=2)+'\n')
if __name__=='__main__':main()
