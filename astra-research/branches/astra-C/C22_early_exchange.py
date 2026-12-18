"""One-pivot improvements in each earlier cut, after replaying all six."""
from collections import Counter
import gzip,json,sys,gc,os
from C22_six_cut_parametric import gauge_pivots,labels
from lita_multi_cut import square,ref
from lita_transport_bridge import move
from lita_exact_block_rank import BASE,OLD,read,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor
from C22_fifth_exchange import screen

def run(n,maxtr=4):
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'));v=next(x for k,x in z.items() if k.startswith(f'{n-4}x{n}x{n}_'));d=n//2
    S=square(ref,n);F,G=gauge_pivots(d);A=labels(d);G[2]=A['T',0,2,d,9];F[3]=A['T',0,1,3,4];
    steps=[*v['steps'][:4],dict(cut=(0,0,'col'),square_ids=True,pivots=F),dict(cut=(0,d-3,'row'),square_ids=True,pivots=G)]
    target=9124;logs=[]
    for i,st in enumerate(steps[:4],1):
        _,q,side=st['cut'];P=st['pivots'];assert st['square_ids'];x,y=(2,0) if side=='row' else (0,2)
        base,opts=screen(S,y,x,q,P,side);stats=dict(Counter(g for g,k,p in opts.values()));print('before',n,i,base,stats,flush=True);trial=[]
        for (u,p),(g,need,group) in sorted(opts.items(),key=lambda z:(-z[1][0],z[0]))[:maxtr]:
            if g<=0:break
            GG=P.copy();GG[u]=int(S.ids[p]);V,stc=S.cut(0,q,side,GG);rec=dict(cut=i,slot=u,previous_id=P[u],pivot=GG[u],immediate_gain=base-V.rank);good=True
            for j,st0 in enumerate(steps[i:],i+1):
                miss=set(st0['pivots'])-set(map(int,V.ids))
                if miss:rec.update(failed_step=j,missing=sorted(miss));good=False;break
                try:V,_=move(V,None,st0)
                except (ValueError,RuntimeError,AssertionError,ZeroDivisionError) as ex:rec.update(failed_step=j,error=str(ex));good=False;break
            if good:
                rec.update(before_borders=V.rank);R=V.rank;file=BASE/f'{"x".join(map(str,V.shape))}_m{R}_C22_early-{i}-{u}-{GG[u]}_Q.txt.gz';
                if V.rank-4<=target:
                    if not file.exists():V.write(file)
                    dims,D=read(file);index={int(j):k for k,j in enumerate(V.ids)};new=[];gone=set();rec['borders']=[]
                    for r in range(d):
                        I=[A['B',r,k] for k in [14,16,15,23,0]]
                        if not set(I).issubset(index):rec['borders'].append((r,'missing'));continue
                        I=[index[j] for j in I];T=[(D[j][0],D[j][3],D[j][1],D[j][2]) for j in I];Y,l,status=run_pencil(T);rec['borders'].append((r,l,status));
                        if not Y:continue
                        assert tensor(Y)==tensor(T);gone.update(I);new.extend((w,xx,yy,zz) for w,zz,xx,yy in Y)
                    Q=[r for j,r in enumerate(D) if j not in gone]+new
                    if len(Q)<=target:
                        out=BASE/f'{"x".join(map(str,dims))}_m{len(Q)}_C22_early-{i}-{u}-{GG[u]}_borders_Q.txt.gz';
                        if not out.exists():write(out,dims,Q)
                        rec['output']=out.name;target=len(Q)
                    rec['rank_final']=len(Q)
            trial.append(rec);print(rec,flush=True);del V;gc.collect()
        logs.append(dict(cut=i,rank=base,exchange_stats=stats,trial=trial));S,_=move(S,None,st)
    (BASE/f'C-FMM-25-early-exchange-n{n}-k{maxtr}.json').write_text(json.dumps(logs,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
