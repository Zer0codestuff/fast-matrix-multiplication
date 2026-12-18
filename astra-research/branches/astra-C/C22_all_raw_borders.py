"""Probe every same-orbit five-slot border, across even-source multi-cut recipes."""
from collections import Counter
from math import comb
from pathlib import Path
import gzip,gc,json,sys
from lita_multi_cut import square,ref
from lita_transport_bridge import move
from lita_exact_block_rank import BASE,OLD,read,write
from C22_pencil_fallback import run_pencil
from lita_triangle_bridge import tensor

def run(n,prefix=4):
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'))
    targets=sorted((k,o) for k,o in z.items() if o['n']==n and len(o['steps'])>=prefix and all('cut' in t for t in o['steps'][:prefix]));
    if n==28 and prefix==6:targets=[(k,o) for k,o in targets if k.startswith('22x28x28')]
    if prefix==4:targets=[(k,o) for k,o in targets if k.startswith(f'{n-4}x{n}x{n}')]
    assert len(targets)==1,[(k,[o['cut'] for o in x['steps'][:prefix]]) for k,x in targets]
    cat,recipe=targets[0];S=square(ref,n);d=n//2
    for step in recipe['steps'][:prefix]:S,_=move(S,None,step)
    q='x'.join(map(str,S.shape))+f'_m{S.rank}_C22_allraw{prefix}_Q.txt.gz';q=BASE/q
    if not q.exists():S.write(q)
    dims,D=read(q);index={int(v):i for i,v in enumerate(S.ids)};N=len(D);his=[];dead=set();new=[];ct=Counter();off=16*comb(d+1,3)+12*d*(d-1)-6;del S;gc.collect()
    for r in range(d):
        I=[off+26*r+i for i in [14,16,15,23,0]];J=[index[i] for i in I if i in index];
        if len(J)<5:his.append(dict(site=r,available=len(J),status='missing'));continue
        hits=[]
        for a in range(3):
            b,c=(a+1)%3,(a+2)%3;V=[(D[i][0],D[i][a+1],D[i][b+1],D[i][c+1]) for i in J];
            Y,s,status=run_pencil(V);hits.append([a,s,status]);
            if Y is None:continue
            assert not dead.intersection(J);dead.update(J);assert tensor(Y)==tensor(V)
            for w,x,y,z in Y:
                Q=[None,None,None];Q[a],Q[b],Q[c]=x,y,z;new.append((w,*Q))
            break
        his.append(dict(site=r,indexes=I,positions=J,available=len(J),hits=hits))
    Y=[w for i,w in enumerate(D) if i not in dead]+new
    out=f'{"x".join(map(str,dims))}_m{len(Y)}_C22_allborders_raw{prefix}_Q.txt.gz';out=BASE/out
    if not out.exists():write(out,dims,Y)
    log=dict(source=cat,source_rank=recipe['rank'],n=n,prefix=prefix,input=q.name,rank_in=N,rank_out=len(Y),output=out.name,sites=his,cuts=[t['cut'] for t in recipe['steps'][:prefix]])
    (BASE/f'C-FMM-25-all-borders-n{n}-prefix{prefix}.json').write_text(json.dumps(log,indent=2)+'\n')
    print(n,prefix,N,len(Y),[(r['site'],r.get('hits',r.get('status'))) for r in his],flush=True)

if __name__=='__main__':
    for n in sys.argv[2:]:run(int(n),int(sys.argv[1]))
