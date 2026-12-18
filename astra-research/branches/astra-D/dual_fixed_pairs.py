"""Generate and validate sparse dual separator certificates over F3."""
import argparse, itertools, json, math
from pathlib import Path
from verify_tensor import read

def axes(dims):
    m,n,p=dims
    ns=(m*n,n*p,p*m)
    X=tuple((i*n+j,j*p+k,k*m+i) for i,j,k in itertools.product(range(m),range(n),range(p)))
    for t in range(3):
        v,w=(t+1)%3,(t+2)%3
        yield ns[v]*ns[w],v,w,[(x[t],ns[w]*x[v]+x[w]) for x in X],ns[w]

def rows_of(dims,terms):
    for N,v,w,target,K in axes(dims):
        pairs=[]
        for t in terms:
            B,C=t[v+1],t[w+1]
            g=math.gcd(*(a for _,a in B));h=math.gcd(*(a for _,a in C))
            pairs.append({i*K+j:(a//g)*(b//h)%3 for i,a in B for j,b in C})
        yield N,pairs,target

def generate(dim,terms,summary):
    # Dense row elimination via NumPy, fully independent of packed-column reduction.
    import numpy as np
    out=[]
    for (N,pairs,targets),stat in zip(rows_of(dim,terms),summary):
        piv=stat['target_witness_basis'];d=len(piv);D={x:i for i,x in enumerate(piv)}
        M=np.zeros((len(pairs)+d,N+d),dtype=np.int16)
        for i,row in enumerate(pairs):
            for j,c in row.items():M[i,j]=c
        for k,j in targets:
            if k in D:M[len(pairs)+D[k],j]=1
        for j in range(d):M[len(pairs)+j,N+j]=1
        # Independently rank the old span alone, not just the augmented system.
        original=M[:len(pairs),:N].copy()
        def eliminate(A,colmax):
            skip=0;good=[]
            for j in range(colmax):
                Q=np.flatnonzero(A[skip:,j])
                if not Q.size:continue
                k=int(Q[0])+skip
                A[[skip,k]]=A[[k,skip]]
                A[skip]=(A[skip]*A[skip,j])%3
                eliminate=np.flatnonzero(A[:,j]);eliminate=eliminate[eliminate!=skip]
                A[eliminate,j:]=(A[eliminate,j:]+6-A[eliminate,j,None]*A[skip,j:])%3
                skip+=1;good.append(j)
                if skip==len(A):break
            return good,skip
        rp=eliminate(original,N)[1]
        js,r=eliminate(M,N)
        assert rp==stat['pair_rank'] and r==stat['rank_after_target']==rp+d
        assert not M[r:].any()
        U=[[(int(j),int(M[i,N+k])) for i,j in enumerate(js) if M[i,N+k]] for k in range(d)]
        out.append(dict(pair=stat['fixed_pair'],ambient=N,target_indices=piv,dual_vectors=U,
                        pair_rank_independent=rp,rank_with_chosen_target_independent=r))
    return out

def validate(dim,terms,cert):
    # This verification is only sparse integer dot products, no Gaussian elimination or NumPy.
    for (N,pairs,targets),rec in zip(rows_of(dim,terms),cert,strict=True):
        assert rec['ambient']==N
        T=dict()
        for i,j in targets:T.setdefault(i,[]).append(j)
        U=rec['dual_vectors']
        assert len(U)==len(rec['target_indices'])
        for h,row in enumerate(U):
            q=dict(row)
            assert len(q)==len(row) and all(0<=j<N and c in (1,2) for j,c in q.items())
            assert all(sum(a*q.get(j,0) for j,a in p.items())%3==0 for p in pairs)
            assert all(sum(q.get(j,0) for j in T[t])%3==int(k==h) for k,t in enumerate(rec['target_indices']))
    return True

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('factors');a.add_argument('input')
    a.add_argument('--generate',action='store_true');a.add_argument('--out')
    arg=a.parse_args();d,t,r,l,h=read(arg.factors)
    raw=json.loads(Path(arg.input).read_text()); assert raw['sha256_uncompressed']==h
    if arg.generate:
        cert=generate(d,t,raw['result'])
        assert validate(d,t,cert)
        out=dict(sha256_uncompressed=h,source_layout=l,axes=cert)
        with Path(arg.out).open('x') as q:json.dump(out,q,separators=(',',':'));q.write('\n')
    else:
        cert=raw['axes'];assert validate(d,t,cert)
    print(json.dumps({row['pair']:{'rank':row['pair_rank_independent'],'plus_target':row['rank_with_chosen_target_independent'],
         'separators':len(row['dual_vectors']),'max_support':max(map(len,row['dual_vectors']))} for row in cert}))
if __name__=='__main__':main()
