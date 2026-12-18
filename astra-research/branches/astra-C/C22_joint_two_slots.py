"""Probe two simultaneous pivot exchanges for a fixed free side of the six-cut restriction."""
from collections import defaultdict,Counter
from itertools import combinations
import json,sys
import numpy as np
from C22_simultaneous_gauge import init,eliminate,materialize,BASE

p=65521;q=65519

def choices(R,M,alive,bound):
    Y=R.any(axis=1);rng=np.random.default_rng(62513);J=[]
    for k in (p,q):
        H=rng.integers(0,k,size=(R.shape[1],3),dtype=np.int64);J.append((R%k)@H%k)
    Q=defaultdict(list);K={};Z={};S={}
    for a,c in enumerate(M.T):
        I=np.flatnonzero(Y&alive&(c!=0)&(c%p!=0)&(c%q!=0));ret=set(np.flatnonzero(~Y&alive&(c!=0)));K[a]=np.flatnonzero(alive&(c!=0));Z[a]=ret;S[a]=set(K[a]);
        f=[]
        for k,b in zip((p,q),J):
            v=c[I]%k;f.append(b[I]*np.array([pow(int(x),-1,k) for x in v],dtype=np.int64)[:,None]%k)
        X=defaultdict(list)
        for i,j in enumerate(I):X[tuple(f[0][i])+tuple(f[1][i])].append(int(j))
        cc=[(len(v)-len(ret),a,j,v) for v in X.values() for j in v[:2] if len(v)-len(ret)>=bound];Q[a]=sorted(cc,key=lambda u:(-u[0],u[2]))[:12]
    return Q,K,Z,S,J,Y

def mod_test(n0,b1,b2,A,J,i,j,c,d,ids,Y,k):
    # normalized target before changing gauge: actual zero rows are determined
    # by two independent modular projections. At k=65521 int64 products stay bounded.
    a,b,c0,d0=int(A[i,c])%k,int(A[i,d])%k,int(A[j,c])%k,int(A[j,d])%k;det=(a*d0-b*c0)%k
    if not det:return None
    u=(d0*J[i]-b*J[j])%k;v=(a*J[j]-c0*J[i])%k
    X=(det*J[ids]-b1[:,None]*u-b2[:,None]*v)%k
    return ~X.any(axis=1)

def run(n,ax,cap):
    state=json.loads((BASE/f'C-FMM-26-simultaneous-six-cut-n{n}-k5.json').read_text());seed=min(state,key=lambda k:(k['rank'],k.get('raw',10**20),k['file']));
    S,Z0,live,rs,cs=init(n);P=seed['pivots'];E=[eliminate(B,D,W) for (B,D,_),W in zip(Z0,P)];R,M,d0=E[ax];alive=E[1-ax][0].any(axis=1)
    Q,K,Z,S0,J,Y=choices(R,M,alive,-1);ct=Counter();cand=[]
    print('state',seed['file'],seed['raw'],len([j for j in Q if Q[j]]),sum(map(len,Q.values())),flush=True)
    for c,d in combinations(sorted(k for k in Q if Q[k]),2):
        overlap=len(Z[c]&Z[d]);
        if overlap==0 and not (S0[c]&S0[d]):continue
        ids=np.union1d(K[c],K[d]);yp=Y[ids];a0=M[ids,c]%p;b0=M[ids,d]%p;a1=M[ids,c]%q;b1=M[ids,d]%q;dead=int((~yp).sum());
        for left in Q[c]:
            for right in Q[d]:
                g0,_,i,groups=left;g1,_,j,others=right
                if i==j:continue
                if not overlap and g0<0 and g1<0:continue
                if g0+g1+overlap<0 and not (M[i,d] and M[j,c]):continue
                z=mod_test(dead,a0,b0,M,J[0],i,j,c,d,ids,yp,p);ct['trials']+=1
                if z is None or int(z.sum())<=dead:continue
                W=mod_test(dead,a1,b1,M,J[1],i,j,c,d,ids,yp,q)
                if W is None:continue
                # [det residues both zero] may overpredict true annihilation; exact replay enforces it.
                h=int((W&z).sum())-dead
                if h<=0:continue
                cand.append((h,c,d,i,j));ct[f'predicted_{h}']+=1
    out=[];print('summary',dict(ct),sorted(cand,reverse=True)[:12],flush=True)
    for h,c,d,i,j in sorted(cand,key=lambda t:(-t[0],t[1:]))[:cap]:
        W=P[ax].copy();W[c]=i;W[d]=j;EE=list(E);B,D,_=Z0[ax];EE[ax]=eliminate(B,D,W);PP=list(P);PP[ax]=W
        X=materialize(n,S,live,EE,PP,f'two-slots-{ax}-{c}-{d}-{i}-{j}');X.update(predicted=h,axis=ax,slots=[c,d],new=[i,j]);print(X['rank'],X['file'],flush=True);out.append(X)
    (BASE/f'C-FMM-26-two-slots-n{n}-axis{ax}.json').write_text(json.dumps(dict(seed=seed['file'],trials=dict(ct),rank=out),indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
