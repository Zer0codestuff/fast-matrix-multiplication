"""Safely mix independently audited factor-map circuits on the exact same term ordering."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import copy,json,sys
from rectangular_cse import load

def run(name='21x26x26',new='E12-TRACE-PROPORTIONAL',old='REG512-REG4096-BLOCK-REFINE-MERGE-DAG-GAUGE'):
    dims,r,Fs,W,src=load(name)
    sources=[Path(f'{a}-{name}.json') for a in (old,new)];S=[json.loads(p.read_text()) for p in sources]
    assert all(tuple(x['format'])==dims and x['rank']==r and x['source']==src for x in S)
    options=[]
    for p in range(3):
        q=[]
        for i,D in enumerate(S):
            X=D['slots'][p]
            for j,opt in enumerate(X['gauge_options']):
                q.append((i,j,list(map(F,opt['output_gauges'])),opt['additions']+opt['scalars']))
        options.append(q)
    scores=[]
    for o1,o2,o3 in product(*options):
        M=(o1,o2,o3);C=sum(x[3] for x in M);p0=C
        scal=sum(abs(w/(a*b*c))!=1 for w,a,b,c in zip(W,*[o[2] for o in M],strict=True))
        scores.append((C+scal,tuple((x[0],x[1]) for x in M),scal,p0))
    scores.sort();seen=set()
    for v,opt,z,base in scores:
        pattern=tuple(i for i,j in opt)
        if pattern in seen:continue
        seen.add(pattern)
        data=dict(format=dims,rank=r,source=src,slots=[],choices=['portfolio']*3,adjusted_weight_count=z,best_linear_mix=v,origins=list(map(str,sources)),mix=[list(i) for i in opt])
        for p,(i,j) in enumerate(opt):
            X=copy.deepcopy(S[i]['slots'][p]);g=X['gauge_options'][j];g['tag']='portfolio'
            X['gauge_options']=[g];data['slots'].append(X)
        k=''.join(map(str,pattern))
        Path(f'E12-MIX-{k}-{name}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
        print(k,v,z,base,opt,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
