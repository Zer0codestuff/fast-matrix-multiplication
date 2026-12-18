"""Translate the exact six-cut N=28 recipe by orbit labels, ending before gauge reductions."""
from itertools import combinations
from pathlib import Path
import gzip,json,sys,gc,os
from lita_multi_cut import square,ref
from lita_transport_bridge import move
from lita_exact_block_rank import BASE,OLD
from C22_N32_transport import pencil_patch
from C22_pencil_fallback import run_pencil
from lita_exact_block_rank import read,write
from lita_triangle_bridge import tensor

def labels(d):
    A=[('T',*v,j) for v in combinations(range(d+1),3) for j in range(16)]
    A += [('E',i,j,k) for a,b in combinations(range(d),2) for i,j in [(a,b),(b,a)] for k in range(6 if (i,j)==(0,1) else 12)]
    A += [('B',i,k) for i in range(d) for k in range(26)];return {k:i for i,k in enumerate(A)}

def gauge_pivots(d):
    A=labels(d);F=[('T',1,2,3,12),('T',0,1,2,4),('T',0,1,2,12),('T',0,1,3,7),('T',0,1,2,1),('T',1,2,3,1),('T',0,1,2,11)]
    F += [('E',j,0,k) for j in range(4,d-1) for k in [5,7]]
    F += [('E',d-1,0,7),('T',0,2,d-1,0),('T',0,2,d,0)]
    G=[('T',0,3,d,10),('T',0,2,d,10),('T',0,2,d,2),('T',2,3,d,0),('T',2,3,d,5),('T',2,3,d,12),('T',0,2,d,5),('T',0,2,d,6)]
    G += [('E',0,j,0) for j in range(4,d-1)]+[('E',0,1,0)]+[('T',0,2,j,4) for j in range(4,d)]
    assert len(F)==len(G)==2*d
    return [A[x] for x in F],[A[x] for x in G]

def run(n,prefix=6):
    z=json.load(gzip.open(OLD/'recipes.json.gz','rt'));v=z[f'{n-4}x{n}x{n}_m'+str(next(x['rank'] for k,x in z.items() if k.startswith(f'{n-4}x{n}x{n}_'))) +'_Q.txt.gz'];d=n//2
    S=square(ref,n);F,G=gauge_pivots(d);assert n!=28 or (F==z['22x28x28_m9125_Q.txt.gz']['steps'][4]['pivots'] and G==z['22x28x28_m9125_Q.txt.gz']['steps'][5]['pivots']);
    swap=os.getenv('C22_LAST_EXCHANGE')=='1';alt='_exchange' if swap else '';
    if swap:
        assert G[2]==labels(d)['T',0,2,d,2]
        G[2]=labels(d)['T',0,2,d,9]
    swap5=os.getenv('C22_FIFTH_EXCHANGE')=='1';
    if swap5:
        assert F[3]==labels(d)['T',0,1,3,7]
        F[3]=labels(d)['T',0,1,3,4];alt+='_fifth'
    steps=v['steps'][:4]+[dict(cut=(0,0,'col'),square_ids=True,pivots=F),dict(cut=(0,d-3,'row'),square_ids=True,pivots=G)]
    his=[]
    for i,step in enumerate(steps[:prefix]):
        S,_=move(S,None,step);his.append(S.rank);print(n,i+1,S.rank,flush=True)
    dims=S.shape;R=S.rank;ids=list(map(int,S.ids));file=BASE/f'{"x".join(map(str,dims))}_m{R}_C22_parametric{prefix}{alt}_Q.txt.gz'
    if not file.exists():S.write(file)
    del S;gc.collect()
    M,D=read(file);index={j:i for i,j in enumerate(ids)};A=labels(d);dead=set();new=[];J=[]
    for r in range(d):
        I=[A['B',r,i] for i in [14,16,15,23,0]]
        if not set(I).issubset(index):continue
        idx=[index[i] for i in I];T=[(D[i][0],D[i][3],D[i][1],D[i][2]) for i in idx];Y,local,status=run_pencil(T);J.append(dict(site=r,shape=local,status=status))
        if not Y:continue
        assert tensor(T)==tensor(Y)
        dead.update(idx);new.extend((w,x,y,z) for w,z,x,y in Y)
    Q=[w for i,w in enumerate(D) if i not in dead]+new
    out=BASE/f'{"x".join(map(str,dims))}_m{len(Q)}_C22_parametric{prefix}{alt}_borders_Q.txt.gz'
    if not out.exists():write(out,dims,Q)
    log=dict(n=n,shape=dims,steps=steps[:prefix],initial=file.name,raw_ranks=his,borders=J,rank=len(Q),output=out.name)
    (BASE/f'C-FMM-25-six-cut-parametric-n{n}-k{prefix}{alt}.json').write_text(json.dumps(log,indent=2)+'\n')
    print(n,prefix,R,len(Q),J,flush=True)

if __name__=='__main__':
    for n in sys.argv[2:]:run(int(n),int(sys.argv[1]))
