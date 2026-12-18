"""Smith-valuation lower bounds on edits to the exact Wells 313 pair lattices."""
from collections import Counter
import itertools,json,math
from pathlib import Path
import numpy as np
from verify_tensor import read

def axes(dims):
    m,n,p=dims
    ns=(m*n,n*p,p*m)
    X=tuple((i*n+j,j*p+k,k*m+i) for i,j,k in itertools.product(range(m),range(n),range(p)))
    for t in range(3):
        v,w=(t+1)%3,(t+2)%3
        yield ns[v]*ns[w],v,w,[(x[t],ns[w]*x[v]+x[w]) for x in X],ns[w],ns[t]

def val_smith(A,base,depth,reverse=False):
    # Work at exact modular residue precision, with division only for a block
    # every entry of which vanishes modulo the prime.
    mod=base**depth
    A=(A[::-1,::-1] if reverse else A).astype(np.int32)%mod
    level=0;ans=[]
    while A.size and level<depth:
        bit=np.any(A%base,axis=1)
        if not np.any(bit):
            assert not np.any(A%base)
            A//=base;mod//=base;level+=1
            continue
        r=int(np.flatnonzero(bit)[0])
        c=int(np.flatnonzero(A[r,:]%base)[-1 if reverse else 0])
        A[[0,r],:]=A[[r,0],:];A[:,[0,c]]=A[:,[c,0]]
        norm=pow(int(A[0,0]),-1,mod)
        # 3^6=729, hence no int32 overflow in any product.
        A=(A[1:,1:]-(A[1:,0,None]*(A[0,None,1:]*norm%mod)))%mod
        ans.append(level)
    return ans

def measure(mats,P,depth,reverse):
    r=[]
    for q,A in mats:
        val=val_smith(A,P,depth,reverse)
        r.append((q,val))
    # If two distinct refinements retain the same nonzero valuations, rank bound is also satisfied externally.
    return r

def exact(dims,terms):
    out=[]
    for N,v,w,target,K,ns in axes(dims):
        P=np.zeros((N,len(terms)),dtype=np.int32);S=np.zeros((N,ns),dtype=np.int32)
        for t,(x,*f) in enumerate(terms):
            a,b=f[v],f[w]
            g=math.gcd(*(a0 for i,a0 in a));h=math.gcd(*(b0 for i,b0 in b))
            for i,c in a:
                for j,q in b:P[i*K+j,t]=(c//g)*(q//h)
        for i,j in target:S[j,i]=1
        V=measure([('P',P),('plus_S',np.concatenate((P,S),axis=1)),
                   ('plus_3S',np.concatenate((P,3*S),axis=1)),
                   ('plus_9S',np.concatenate((P,9*S),axis=1))],3,6,False)
        for label,lst in V:print('UVW'[v]+'UVW'[w],label,len(lst),dict(Counter(lst)),flush=True)
        lf=dict(V);k=len(V[0][1]);assert all(len(a)==k for _,a in V)
        # An independently checkable full-rank witness over Q: we only use result if k matches
        # the number of pair columns, or a separately exact rank has been computed.
        good=k==len(terms)
        lengths={text:sum(a) for text,a in V}
        assert lengths['P']==lengths['plus_9S']
        mu=lengths['plus_3S']-lengths['plus_S']
        e2=lengths['P']-lengths['plus_3S']
        out.append(dict(pair='UVW'[v]+'UVW'[w],rank=k,rank_equals_number_pair_columns=good,
                        valuation_histograms={label:dict(Counter(a)) for label,a in V},
                        lengths=lengths,prime3_generator_count=mu,order3only_generators=mu-e2,order9_generators=e2))
    return out
d,t,r,l,h=read('../../../.local/ref/matmul/7x7x9_m313_Q.json')
R=dict(input_sha=h,arith='known target contained in Q span of pair; depth 6; completion check required', results=exact(d,t))
with Path('pair_smith_adic_result.json').open('x') as q:json.dump(R,q,indent=2);q.write('\n')
print(json.dumps(R))
