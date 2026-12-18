"""Score the easiest exact one-coordinate extension of a six-cut witness."""
from collections import Counter,defaultdict
import sys,json
from pathlib import Path
import numpy as np
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense
from lita_multi_cut import apply,Scheme

def run(path,top,axis=None,coord=None,mode=None):
    ds,R=wire_read(path);step=3*max(ds)-sum(ds)+1;prefix='seventh' if step==7 else f'cut{step}';S=[];cs=[Counter() for x in range(3)];rs=[Counter() for x in range(3)];D=[]
    for ax in range(3):
        n,m=ds[ax],ds[(ax+1)%3];Q=np.zeros((len(R),n,m),dtype=np.int64)
        FL=Q.reshape(len(R),-1)
        for i,r in enumerate(R):
            v=r[ax+1];x=set();y=set()
            for k,c in dense(v).items():
                FL[i,k]=c;u,w=divmod(k,m);x.add(u);y.add(w)
            if len(x)==1:rs[ax][next(iter(x))]+=1
            if len(y)==1:cs[ax][next(iter(y))]+=1
        S.append(Q)
    W=Scheme(S,[w[0] for w in R],np.arange(len(R)));out=[]
    for ax in range(3):
        C=cs[(ax-1)%3];A=rs[ax];
        for q in range(ds[ax]):
            out.extend([(C[q],ax,q,'row'),(A[q],ax,q,'col')]);
    out.sort(reverse=True);print('raw direct kills',out[:24],flush=True)
    H=[]
    for dr,ax,q,side in [x for x in out if (axis is None or x[1]==axis) and (coord is None or coord==x[2]) and (mode is None or mode==x[3])][:top]:
        # Rotate cyclically so the selected shared space is axis zero.
        ij=[(ax+t)%3 for t in range(3)];Q=Scheme([W.factors[j] for j in ij],W.weights,W.ids)
        Y=Q.factors[0 if side=='row' else 2];X=Q.factors[2 if side=='row' else 0];
        if side=='col':X=X.transpose(0,2,1);Y=Y.transpose(0,2,1)
        mask=np.arange(ds[ax])!=q;
        direct=np.any(X[:,:,mask],axis=(1,2));active=np.any(Y[:,q,:],axis=1);ext=np.flatnonzero(active & ~direct).tolist()
        Z,log=apply(Q,[q],side,ext,'greedy');print(ax,q,side,dr,log['rank'],flush=True)
        target=BASE/f'{"x".join(map(str,Z.shape))}_m{Z.rank}_C22_{prefix}-{ax}-{q}-{side}_Q.txt.gz'
        if not target.exists():Z.write(target)
        H.append(dict(rank=Z.rank,shape=Z.shape,output=target.name,axis=ax,q=q,side=side,direct=dr,pivots=ext,metric=log))
    (BASE/f'C-FMM-26-{prefix}-{path.name.split("_")[0]}-top{top}-axis{axis}.json').write_text(json.dumps(dict(input=path.name,raw=out,chosen=H),indent=2)+'\n')

if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else None,int(sys.argv[4]) if len(sys.argv)>4 else None,sys.argv[5] if len(sys.argv)>5 else None)
