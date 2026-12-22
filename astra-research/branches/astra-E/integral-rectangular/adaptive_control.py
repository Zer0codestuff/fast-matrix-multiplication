#!/usr/bin/env python3
"""Matched public integral coordinate-adaptive bounded comparison."""
from compare import *
def widths(x,d):
    for c in itertools.combinations(range(1,x),d-1):
        a=(0,*c,x);yield tuple(v-u for u,v in zip(a,a[1:]))

def role(z,j):
    U,V,W=z;bm=np.any
    # rows or columns of the coefficient matrices, not rank-one factors.
    if j==0:return U.any(axis=2),W.any(axis=2)
    if j==1:return U.any(axis=1),V.any(axis=2)
    return V.any(axis=1),W.any(axis=1)
def pareto(X,W):
    # Compute unique effective-width rows; trilinear leaf price is monotone.
    X,indices=np.unique(X,axis=0,return_index=True)
    s=X.sum(axis=1)
    ids=np.argsort(s,kind='stable')
    live=[]
    for i in ids:
        x=X[i]
        if len(live)and np.any(np.all(X[live]<=x,axis=1)):continue
        live.append(i)
    return X[live],W[indices[live]]

def solve(C,data,targets):
    cap=max(max(k)for k in C)
    price=np.zeros((cap+1,)*3,dtype=np.int32)
    for k in itertools.product(range(1,cap+1),repeat=3):
        price[k]=C[tuple(sorted(k))]
    pool=[]
    for r in data:
        if max(r['format'])>4 or r['rank']>45:continue
        try:T=parse(r)
        except (ValueError,AssertionError,IndexError):continue
        if T is not None:pool.append((r['file'],r['format'],T))
    out=[dict(target=k,prior=C[k],best=C[k],recipe=None,all_outer_rows=0,frontier_rows=0)for k in targets]
    for path,s,T in pool:
        for report in out:
            k=report['target']
            for t in sorted(set(itertools.permutations(k))):
                if any(a>b for a,b in zip(s,t)):continue
                M=[];P=[]
                raw=1;pr=1
                for a,(x,y) in enumerate(zip(t,s)):
                    W=np.array(list(widths(x,y)),dtype=np.int16)
                    L,R=role(T,a)
                    u=np.max(W[:,None,:]*L[None,:,:],axis=2)
                    v=np.max(W[:,None,:]*R[None,:,:],axis=2)
                    E=np.minimum(u,v)
                    raw*=len(W)
                    e,w=pareto(E,W);pr*=len(w);M.append(e);P.append(w)
                A,B,D=M
                report['all_outer_rows']+=raw;report['frontier_rows']+=pr
                val=report['best']
                # Exact matched lower bound for each A-profile; individual B/C
                # minima eliminate the full Cartesian tail only if already priced out.
                mb=B.min(axis=0);mc=D.min(axis=0)
                for i,a in enumerate(A):
                    if price[a,mb,mc].sum()>=val:continue
                    v=price[a[None,None,:],B[:,None,:],D[None,:,:]].sum(axis=-1)
                    u=int(v.argmin());z=int(v.flat[u])
                    if z<val:
                        val=z;b,c=divmod(u,len(D))
                        report['best']=z;report['recipe']=[path,t,P[0][i].tolist(),P[1][b].tolist(),P[2][c].tolist()]
                        print('lower prior',report,flush=True)
        print('outer',path,len(T[0]),flush=True)
    return out

def main():
    data=load();cap=int(sys.argv[1])if len(sys.argv)>1 else 16
    C,K=prior(cap,data,[((8,8,8),336,'D1047'),((8,12,12),720,'D1071')])
    targets=[(8,16,16),(12,16,16),(16,16,16)] if cap==16 else [(16,16,20)]
    o=solve(C,data,targets)
    f=HERE/f'adaptive-cap{cap}.json';f.write_text(json.dumps(o,indent=2)+'\n')
    print(o,sh(f),flush=True)
if __name__=='__main__':main()
