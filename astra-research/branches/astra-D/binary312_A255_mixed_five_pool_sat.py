"""Exact all-coordinate minimum Hamming support for reconstructed mixed packets."""
from pathlib import Path
from collections import Counter
import json,inspect
from itertools import product
from time import perf_counter
from argparse import ArgumentParser
import binary312_patch_catalog_sat as P
from binary312_trade_census import D,load_all,bits,exact,target,rref_kernel,optimize

def col(t):
 a,b,c=map(lambda z:list(bits(z)),t)
 return sum(1<<(D[2]*(D[1]*i+j)+k) for i,j,k in product(a,b,c))

def load(opt):
 T=load_all()[0];assert exact(T)==target
 Q=list(T);S=set(T);stat=Counter()
 def add(A,source):
    assert len(A)==313 and exact(A)==target,(source,len(A))
    for t in sorted(set(A)-S):Q.append(t);S.add(t);stat[source]+=1
 for path in opt.sources:
    for j in json.loads(path.read_text())['genuine']:
        A=[tuple(t)for t in j['scheme']]
        if len(A)<313:
            assert exact(A)==target
            opt.output.with_name(opt.output.stem+'_WIN.json').write_text(json.dumps(A));raise SystemExit(0)
        add(A,path.name)
 if opt.cross:
    for path in sorted(Path('.').glob('binary312_A255_forced_nonlinear_seed_*.in')):
        with path.open() as f:
            n=int(f.readline());A=[tuple(map(int,L.split()))for L in f]
        assert n==len(A)
        add(A,'forced-factorized')
 assert len(set(Q))==len(Q)
 return T,Q,stat

def run(opt):
 template=inspect.getsource(P.solve_group)
 template=template.replace('EncType.seqcounter','EncType.'+opt.encoding).replace("'40'","'"+str(opt.seconds)+"'").replace("timeout=44","timeout="+str(opt.seconds+5))
 exec(template,P.__dict__)
 t=perf_counter();T,Q,stat=load(opt);C=[col(x)for x in Q]
 r,G,H=rref_kernel(C)
 print('exact',len(C),'rank',r,'by source',dict(stat),'groups',sorted((len(H[k]),len(G[k]))for k in G),flush=True)
 O=[]
 for k,K in G.items():
    I=H[k];A=[C[i]for i in I];base=sum(1<<j for j,i in enumerate(I)if i<313)
    if len(K)<=16:
        lo,u,_,_=optimize(A,base,16); status='exact-gray'
    else:
        yes,u=P.solve_group(A,base,base.bit_count()-1,opt.output.stem+f'_grp{min(I)}_{len(I)}_{len(K)}')
        lo=base.bit_count() if u is None else u.bit_count();status={None:'timeout',False:'exact-sat-unsat',True:'SAT candidate'}[yes]
    q=dict(group=min(I),columns=len(I),nullity=len(K),baseline=base.bit_count(),lower_found=lo,status=status);O.append(q);print(q,flush=True)
    opt.output.write_text(json.dumps(dict(columns=len(C),rank=r,sources=stat,groups=O,seconds=perf_counter()-t),indent=2)+'\n')
    if lo<base.bit_count():
        J=set(I);U=[t for j,t in enumerate(T)if j not in J]+[Q[I[i]]for i in bits(u)]
        assert len(U)<313 and exact(U)==target
        opt.output.with_name(opt.output.stem+'_WIN.json').write_text(json.dumps(U));break
if __name__=='__main__':
 P0=ArgumentParser();P0.add_argument('output',type=Path);P0.add_argument('sources',nargs='+',type=Path);P0.add_argument('--cross',action='store_true');P0.add_argument('--seconds',type=int,default=80);P0.add_argument('--encoding',choices=('cardnetwrk','totalizer','seqcounter'),default='cardnetwrk');run(P0.parse_args())
