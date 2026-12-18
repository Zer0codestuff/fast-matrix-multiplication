"""Optimize the preceding column cut, scoring exact downstream rank after six cuts."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import gzip,json,sys,gc
import numpy as np
from C22_six_cut_parametric import gauge_pivots,labels
from lita_multi_cut import square,ref
from lita_transport_bridge import move
from lita_exact_block_rank import BASE,OLD,read,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor
from construct import independent_columns,scaled_inverse

def screen(S,y,x,q,G,side):
    if side=='col':
        Y=S.factors[y].transpose(0,2,1);X=S.factors[x].transpose(0,2,1)
    else:Y=S.factors[y];X=S.factors[x]
    k=S.rank;N=Y.shape[2];leave=np.arange(Y.shape[1])!=q;
    p0=np.array([i for i in range(Y.shape[1]*N) if i//N!=q],dtype=np.int64);rows=Y.reshape(k,-1);kept_direct=np.any(X[:,:,leave],axis=(1,2));
    idx={int(j):i for i,j in enumerate(S.ids)};P=[idx[i] for i in G]
    b=Y[:,q,:];cols=independent_columns(b[P]);den,inv=scaled_inverse(b[P][:,cols]);Alpha=b[:,cols]@inv;
    R=(den*rows-Alpha@rows[P])[:,p0];active=R.any(axis=1)&kept_direct;expected=int(active.sum());rng=np.random.default_rng(15229);prs=[65521,65519];J=[]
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
            if g<-2:continue
            ident=(u,group[0]);opts[ident]=(g,need,group)
    return expected,opts

def run(n,maxtr=12):
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'));v=next(x for k,x in z.items() if k.startswith(f'{n-4}x{n}x{n}_'));d=n//2
    S=square(ref,n);F0,G=gauge_pivots(d);A=labels(d);G[2]=A['T',0,2,d,9]
    for t in v['steps'][:4]:S,_=move(S,None,t)
    base,opts=screen(S,2,0,0,F0,'col')
    print('base',n,base,Counter(g for g,k,p in opts.values()),flush=True)
    visits=[];best=9127
    for (u,p),(g,need,group) in sorted(opts.items(),key=lambda z:(-z[1][0],z[0]))[:maxtr]:
        gg=F0.copy();gg[u]=int(S.ids[p]);V,st=S.cut(0,0,'col',gg);rec=dict(slot=u,old_id=F0[u],new_id=gg[u],rank5=V.rank,predicted5=base-g,old_resurrected=need,zeroed_ids=[int(S.ids[j]) for j in group]);
        V_ids=set(map(int,V.ids));must=set(G);must.update(A['B',r,i] for r in (2,3) for i in [14,16,15,23,0]);
        if not must.issubset(V_ids):rec['missing_ids']=sorted(must-V_ids);visits.append(rec);continue
        try:W,st=V.cut(0,d-3,'row',G)
        except (ValueError,RuntimeError,AssertionError,ZeroDivisionError) as ex:rec['cut6_error']=str(ex);visits.append(rec);continue
        rec['rank6']=W.rank;print(rec,flush=True)
        if W.rank-2>best:visits.append(rec);continue
        file=BASE/f'{"x".join(map(str,W.shape))}_m{W.rank}_C22_fifth{u}_{gg[u]}_Q.txt.gz';
        if not file.exists():W.write(file)
        dims,D=read(file);index={int(j):i for i,j in enumerate(W.ids)};new=[];gone=set();rec['borders']=[]
        for r in (2,3):
            I=[A['B',r,i] for i in [14,16,15,23,0]]
            if not set(I).issubset(index):rec['borders'].append((r,'missing'));continue
            I=[index[j] for j in I];T=[(D[i][0],D[i][3],D[i][1],D[i][2]) for i in I];Y,l,status=run_pencil(T);rec['borders'].append((r,l,status));
            if not Y:continue
            assert tensor(Y)==tensor(T);gone.update(I);new.extend((w,x,y,z) for w,z,x,y in Y)
        Q=[r for i,r in enumerate(D) if i not in gone]+new
        if len(Q)<=best:
            out=BASE/f'{"x".join(map(str,dims))}_m{len(Q)}_C22_fifth{u}_{gg[u]}_borders_Q.txt.gz';
            if not out.exists():write(out,dims,Q)
            rec['output']=out.name;best=len(Q)
        rec['rank_final']=len(Q);visits.append(rec);print('after borders',rec,flush=True)
    (BASE/f'C-FMM-25-fifth-exchange-n{n}-k{maxtr}.json').write_text(json.dumps(dict(n=n,expected=base,exchange_stats=dict(Counter(g for g,k,p in opts.values())),trial=visits),indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
