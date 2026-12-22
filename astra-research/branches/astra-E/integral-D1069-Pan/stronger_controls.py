#!/usr/bin/env python3
"""Public/adaptive integer controls for the best already-priced projected scalar strips."""
from replay import *
from adaptive_control import solve
from gauge_ragged import flag_options
from ragged_pan import match,simultaneous
@lru_cache(None)
def cached_match(s,prices):
    return match(s,dict(prices))
from materialize import coef,ordinary

def bounded_coordinate(C,data,tt):
    v=np.zeros((49,)*3,dtype=np.int32)
    for k in itertools.product(range(1,49),repeat=3):
        v[k]=C[tuple(sorted(k))]
    from adaptive_control import role,pareto,widths
    best=(C[tt],None);tested=0;front=0
    @lru_cache(None)
    def wide(n,s):return np.array([a for a in widths(n,s)if s<=3 or len(set(a))<=2],dtype=np.int16)
    for x in data:
        if max(x['format'])>4 or x['rank']>45:continue
        try:T=parse(x)
        except (ValueError,AssertionError,IndexError):continue
        if T is None:continue
        for t in sorted(set(itertools.permutations(tt))):
            P=[]
            for a,(n,z)in enumerate(zip(t,x['format'],strict=True)):
                if n<z:break
                A,B=role(T,a);W=wide(n,z)
                d=np.minimum((W[:,None,:]*A).max(axis=2),(W[:,None,:]*B).max(axis=2))
                P.append(pareto(d,W))
            if len(P)!=3:continue
            A,B,D=[w for w,q in P]
            mb=B.min(axis=0);mc=D.min(axis=0)
            front+=len(A)*len(B)*len(D)
            for i,a in enumerate(A):
                if int(v[a,mb,mc].sum())>=best[0]:continue
                z=v[a[None,None,:],B[:,None,:],D[None,:,:]].sum(axis=-1);tested+=z.size
                w=int(z.min())
                if w>=best[0]:continue
                j,k=np.unravel_index(z.argmin(),z.shape)
                best=w,dict(source=x['file'],shape=t,widths=[b[q].tolist()for (d,b),q in zip(P,(i,j,k),strict=True)],
                    child_shapes=list(zip(A[i].tolist(),B[j].tolist(),D[k].tolist(),strict=True)))
    return dict(shape=tt,rank=best[0],recipe=best[1],front_profiles=front,priced_profiles=tested)
def dp_match(t,data,C,K):
    f=np.array(t)
    best=(C[t],None);bestpo=(C[t],None);scans=0
    for z in data:
        if z['rank']!=7 or z['format']!=[2]*3:continue
        try:T=parse(z)
        except (ValueError,AssertionError,IndexError):continue
        if T is None:continue
        for tt in sorted(set(itertools.permutations(t))):
            P=[flag_options(T,a,n)for a,n in enumerate(tt)]
            for a,b,c in itertools.product(*P):
                scans+=1;q=tuple(zip(a[0],b[0],c[0],strict=True))
                s,p,br=cached_match(q,tuple((i,C[i]) for i in sorted({tuple(sorted(x))for x in q})))
                x=dict(format=tt,path=z['file'],widths=[a[1][0],b[1][0],c[1][0]],gauges=[a[1][1],b[1][1],c[1][1]],leaves=q)
                if s<best[0]:best=s,x|{'pairs':p}
                if br<bestpo[0]:bestpo=br,x
    return dict(shape=t,unpaired_GL2=bestpo,paired_GL2=best,scans=scans)

if __name__=='__main__':
    data=load();C,K=load_prices(48)
    opts=[(20,27,28),(20,21,28),(21,28,28),(20,23,28),(20,20,27),(20,24,25),(13,28,28),(16,21,28),(16,16,21)] 
    S=[tuple(map(int,x.split(',')))for x in sys.argv[1:]if not x.startswith('--')] or opts
    single='--coordinate-only' in sys.argv
    out=[]
    for t in S:
        A=bounded_coordinate(C,data,t)
        print('coordinate',A,flush=True)
        M=None if single else dp_match(t,data,C,K)
        out.append(dict(shape=t,coordinate=A,complete_GL2=M))
        (H/('stronger-coordinate-controls.json' if single else 'stronger-controls.json')).write_text(json.dumps(out,indent=2)+'\n')
        print('CONTROL',out[-1],flush=True)
