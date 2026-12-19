"""Recombine thousands of independently exact scheme differences at product-set level."""
from pathlib import Path
import json, random
from itertools import combinations
from collections import Counter
from argparse import ArgumentParser
from binary312_trade_census import bits,load_all,exact,target

def run(opt):
    T=load_all();A=T[0];assert exact(A)==target
    Q=list(A);X={x:i for i,x in enumerate(Q)};U=(1<<len(A))-1
    def mask(s):
        v=0
        for t in s:
            j=X.get(t)
            if j is None:j=len(Q);X[t]=j;Q.append(t)
            v^=1<<j
        return v
    D=set();files=[]
    for path in opt.sources:
        J=json.loads(path.read_text());stat=Counter()
        for g in J['genuine']:
            R=[tuple(t)for t in g['scheme']];assert exact(R)==target
            w=mask(R);a=U^w
            if a:D.add(a);stat[a.bit_count()]+=1
        files.append([path.name,dict(stat)])
    for path in sorted(Path('.').glob('binary312_A255_forced_nonlinear_seed_*.in')):
        with path.open() as f:
            n=int(f.readline());T0=[tuple(map(int,L.split()))for L in f]
        assert n==len(T0)
        if exact(T0)==target:D.add(U^mask(T0))
    D=sorted(D);state={U};stage=Counter()
    def merge(y):
        W=[Q[i]for i in bits(y)]
        assert len(W)<313 and exact(W)==target
        print('WIN',len(W),flush=True);opt.output.with_name(opt.output.stem+'_WIN.json').write_text(json.dumps(W));raise SystemExit(0)
    print('directions',len(D),'candidate products',len(Q),files,flush=True)
    for x in D:
        y=U^x;w=y.bit_count()
        if w<313:merge(y)
        if w==313:state.add(y)
    for x,z in combinations(D,2):
        y=U^x^z;w=y.bit_count()
        if w<313:merge(y)
        if w==313:state.add(y)
    print('two-step rank313 states',len(state),flush=True)
    R=random.Random(3934203)
    v=list(state);selected=set(v);Z=Counter()
    # Sparse transition support candidates first, then moves that link to lots of global seeds.
    seeds=[x for x in D if x.bit_count()<20];random_pool=seeds or D
    for epoch in range(opt.iterations):
        y=R.choice(v)
        x=R.choice(random_pool if epoch%10 else D);z=y^x;w=z.bit_count()
        Z[w]+=1
        if w<313:merge(z)
        if w==313 and z not in selected:
            selected.add(z)
            if len(selected)<100000 and (len(selected)<5000 or R.randrange(8)==0):v.append(z)
        if epoch%100000==0:print(epoch,'seen',len(selected),'pool',len(v),flush=True)
    U0=dict(products=len(Q),directions=len(D),files=files,two_step=len(state),seen=len(selected),rank_hist=dict(Z))
    opt.output.write_text(json.dumps(U0,indent=2)+'\n');print({k:v for k,v in U0.items() if k not in ('files','rank_hist')},flush=True)
if __name__=='__main__':
    P=ArgumentParser();P.add_argument('output',type=Path);P.add_argument('sources',nargs='+',type=Path);P.add_argument('--iterations',type=int,default=2000000);run(P.parse_args())
