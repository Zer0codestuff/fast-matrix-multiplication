"""Exact one-pivot exchange optimization for the last cut, retaining the two borders."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import gzip,json,sys,gc,os
import numpy as np
from C22_six_cut_parametric import gauge_pivots,labels
from lita_multi_cut import square,ref
from lita_transport_bridge import move
from lita_exact_block_rank import BASE,OLD,read,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor
from construct import independent_columns,scaled_inverse

def run(n,maxtr=12):
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'));v=next(x for k,x in z.items() if k.startswith(f'{n-4}x{n}x{n}_'));d=n//2
    S=square(ref,n);F0,G=gauge_pivots(d)
    swap=os.getenv('C22_LAST_EXCHANGE')=='1';alt='_second' if swap else '';
    if swap:
        assert G[2]==labels(d)['T',0,2,d,2]
        G[2]=labels(d)['T',0,2,d,9]
    t0=v['steps'][:4]+[dict(cut=(0,0,'col'),square_ids=True,pivots=F0)]
    for t in t0:S,_=move(S,None,t)
    y=S.factors[0];xc=S.factors[2];q=d-3;k=S.rank;leave=np.arange(y.shape[1])!=q;
    p0=np.array([i for i in range(y.shape[1]*n) if i//n!=q],dtype=np.int64);rows=y.reshape(k,-1);kept_direct=np.any(xc[:,:,leave],axis=(1,2));
    idx={int(j):i for i,j in enumerate(S.ids)};P=[idx[i] for i in G];
    b=y[:,q,:];cols=independent_columns(b[P]);den,inv=scaled_inverse(b[P][:,cols]);Alpha=b[:,cols]@inv;
    R=(den*rows-Alpha@rows[P])[:,p0];active=R.any(axis=1)&kept_direct;expected=int(active.sum());
    A=labels(d);pool=[int(idx[A['B',r,i]]) for r in (2,3) for i in [14,16,15,23,0]];assert np.all(active[pool])
    rng=np.random.default_rng(15229);prs=[65521,65519];J=[]
    for p in prs:
        H=rng.integers(0,p,size=(R.shape[1],3),dtype=np.int64);J.append((R%p)@H%p)
    opts={}
    for u in range(len(P)):
        c=Alpha[:,u];dead=~active&kept_direct&(c!=0);need=int(dead.sum());ind=np.flatnonzero(active&(c!=0));
        proj=[]
        for p,X in zip(prs,J):
            v=c[ind]%p;units=np.flatnonzero(v!=0);c0=np.zeros(len(v),dtype=np.int64);c0[units]=[pow(int(v[i]),-1,p) for i in units];proj.append(X[ind]*c0[:,None]%p)
        H=defaultdict(list)
        for k,pos in enumerate(ind):
            if not all(c[pos]%p for p in prs):continue
            H[tuple(proj[0][k])+tuple(proj[1][k])].append(int(pos))
        for group in H.values():
            g=len(group)-need
            if g<0:continue
            ident=(u,group[0]);opts[ident]=(g,need,group)
    print('base',n,expected,Counter(g for g,k,p in opts.values()),flush=True)
    visited=[];best=None
    for (u,p),(g,need,group) in sorted(opts.items(),key=lambda z:(-z[1][0],z[0]))[:maxtr]:
        gg=G.copy();gg[u]=int(S.ids[p]);V,st=S.cut(0,q,'row',gg);rec=dict(slot=u,old_id=G[u],new_id=gg[u],rank=V.rank,predicted=expected-g,old_resurrected=need,zeroed_ids=[int(S.ids[j]) for j in group]);
        print(n,rec,flush=True)
        assert V.rank>=expected-g # a collision may only overstate the improvement
        if V.rank>expected:continue
        file=BASE/f'{"x".join(map(str,V.shape))}_m{V.rank}_C22_exchange{alt}{u}_{gg[u]}_Q.txt.gz';
        if not file.exists():V.write(file)
        dims,D=read(file);index={int(j):i for i,j in enumerate(V.ids)};new=[];gone=set();rec['borders']=[]
        for r in (2,3):
            I=[A['B',r,i] for i in [14,16,15,23,0]]
            if not set(I).issubset(index):rec['borders'].append((r,'missing'));continue
            I=[index[j] for j in I];T=[(D[i][0],D[i][3],D[i][1],D[i][2]) for i in I];W,l,status=run_pencil(T);rec['borders'].append((r,l,status));
            if not W:continue
            assert tensor(W)==tensor(T);gone.update(I);new.extend((w,x,y,z) for w,z,x,y in W)
        Q=[r for i,r in enumerate(D) if i not in gone]+new;out=BASE/f'{"x".join(map(str,dims))}_m{len(Q)}_C22_exchange{alt}{u}_{gg[u]}_borders_Q.txt.gz';
        if not out.exists():write(out,dims,Q)
        rec.update(output=out.name,rank_final=len(Q));visited.append(rec);print('after borders',rec,flush=True)
    (BASE/f'C-FMM-25-exchange-n{n}-k{maxtr}{alt}.json').write_text(json.dumps(dict(n=n,expected=expected,exchange_stats=dict(Counter(g for g,k,p in opts.values())),trial=visited),indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
