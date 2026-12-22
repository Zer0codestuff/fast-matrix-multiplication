from pathlib import Path
import numpy as np
import random,json
P=Path(__file__).parent
rng=random.Random(412)

def matinv(A,p):
    n=len(A);B=np.concatenate((A.copy()%p,np.eye(n,dtype=np.int64)),axis=1)
    for i in range(n):
        pos=np.flatnonzero(B[i:,i])
        if not len(pos):return None
        j=i+int(pos[0]);B[[i,j]]=B[[j,i]]
        B[i]=B[i]*pow(int(B[i,i]),-1,p)%p
        co=B[:,i].copy();co[i]=0;B=(B-co[:,None]*B[i])%p
    return B[:,n:]

def witness(A,groups,p,lam):
    O=[A*((groups[None,:]==j).astype(np.int64)-(groups[:,None]==j))%p for j in range(len(lam))]
    J=sum(a*b for a,b in zip(lam,O))%p;Ju=matinv(J,p)
    if Ju is None:return None
    Ts=[Ju@a%p for a in O];N=len(A);D=N*N
    piv=[];rows=[];ms=[];trace=[]
    def add(T,b,j):
        v=T.reshape(-1).copy()
        # One elimination at a time: later pivots may contain earlier positions,
        # but each new vector is cleaned at all previously chosen pivots.
        for r,q in zip(rows,piv):
            if v[q]:v=(v-v[q]*r)%p
        nz=np.flatnonzero(v)
        if not len(nz):return
        i=int(nz[0]);rows.append(v*pow(int(v[i]),-1,p)%p);piv.append(i);ms.append(T);trace.append([b,j,i])
    add(np.eye(N,dtype=np.int64),-1,-1)
    k=0
    while k<len(ms) and len(ms)<D:
        T=ms[k]
        for j,B in enumerate(Ts):
            add(T@B%p,k,j)
            if len(ms)==D:break
        k+=1
    if len(ms)==D:return trace
    return {'generated_dimension':len(ms)}

seen=[]
for w in (2,4,6,8):
    N=5*w;groups=np.repeat(np.arange(5),w)
    for t in range(120):
        blocks=[]
        for i in range(5):
            while True:
                A=np.array([[rng.randrange(2) for _ in range(w)] for _ in range(w)],dtype=np.int64)
                if matinv(A,2) is not None:break
            blocks.append(A)
        X=np.vstack(blocks);A=X@X.T%2;A[groups[:,None]==groups[None,:]]=0
        for p in (5,7,3,11):
            lam=tuple(j%p for j in range(5))
            T=witness(A,groups,p,lam)
            if T is None:
                seen.append([w,t,p,'singular_generator'])
            elif type(T)==dict:
                seen.append([w,t,p,T['generated_dimension']])
            else:
                x={'status':'found','w':w,'trials_at_width':t+1,'dimension':N,'prime':p,'weights':lam,
                   'field2_gram_block_factors':[B.tolist()for B in blocks], 'offdiagonal_adjacency':A.tolist(),'word_span_pivots':T,
                   'earlier_checks':seen}
                (P/'result.json').write_text(json.dumps(x,indent=2)+'\n')
                print(w,t,p,len(T),len(seen),flush=True)
                raise SystemExit
    print('done',w,len(seen),flush=True)
(P/'result.json').write_text(json.dumps({'status':'none','earlier_checks':seen},indent=2)+'\n')

