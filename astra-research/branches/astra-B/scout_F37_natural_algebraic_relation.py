"""Look for low-degree algebraic (not just rational) F37 multichart coordinates."""
from pathlib import Path
from itertools import product
from flint import nmod_mat
import numpy as np
import json,time,sys
def main(p,d,selection):
    K=json.loads(Path(f'4x4x4_48_201_public_rank16_natural_multichart_{d}-p{p}.json').read_bytes());H=[tuple(v)for v in K['indices']];V=np.array(K['series'],dtype=np.int64);xi={x:i for i,x in enumerate(H)}
    q=[(i,j)for i,j in product(range(1,6),repeat=2)if i*j>1 and (i+1)*sum(sum(h)<=j for h in H)<len(H)-10];q.sort(key=lambda k:(k[0]+k[1],max(k)))
    M=[]
    for deg in sorted({b for a,b in q}):
        js=[h for h in H if sum(h)<=deg]
        R=np.array([[xi.get(tuple(x-y for x,y in zip(g,h,strict=True)),len(H))for h in js]for g in H],dtype=np.int32)
        M.append((deg,js,R))
    MM={j:(S,R)for j,S,R in M};tm=time.monotonic();Z=[]
    choose=selection or [i for i in range(V.shape[1])if len(set(V[:,i]))>5][:8]
    spl=[]
    for g in H:
        a=np.array([xi[s]for s in product(*(range(v+1)for v in g))],dtype=np.int32)
        b=np.array([xi[tuple(x-y for x,y in zip(g,H[i],strict=True))]for i in a],dtype=np.int32)
        spl.append((a,b))
    for k in choose:
        W=[np.zeros(len(H)+1,dtype=np.int64)for i in range(6)];W[0][0]=1;W[1][:-1]=V[:,k]
        for j in range(2,6):W[j][:-1]=[(W[j-1][a]@W[1][b])%p for a,b in spl]
        ans=None
        for a,b in q:
            she,R=MM[b];cols=[S[R]for S in W[:a+1]];X=np.hstack(cols)
            B,r=nmod_mat(X.tolist(),p).rref();N=X.shape[1]
            if r==N:continue
            co=[next(j for j in range(N)if B[i,j])for i in range(r)];free=[j for j in range(N)if j not in co];U=[]
            xp=[(i,h)for i in range(a+1)for h in she]
            for j in free[:10]:
                C=[0]*N;C[j]=1
                for i,k0 in enumerate(co):C[k0]=-int(B[i,j])%p
                U.append([[i,h,c]for (i,h),c in zip(xp,C,strict=True)if c])
            ans=dict(coord=k,degrees=(a,b),rank=r,equations=len(H),coefficients=N,nullity=len(free),relation=U);break
        print(k,None if ans is None else {a:b if a!='relation'else list(map(len,b))for a,b in ans.items()},time.monotonic()-tm,flush=True)
        Z.append(ans);Path(f'DPS48-F37-ALGEBRAIC-PROBE-d{d}-p{p}.json').write_text(json.dumps(Z,indent=2)+'\n')
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]),list(map(int,sys.argv[3:])))
