"""Read the pinned public standard-basis PLinOpt catalog (no uploads)."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from urllib.request import urlopen
from collections import Counter,defaultdict
import sys,json,hashlib,itertools,math
from slp_tools import parse,calc,info,transpose,tensor_ok,F
from projective_public import primitive

SHA='71b73568df83a52956e5050e9cc8a4f69c2da9d1'
CAT=['201','201-balanced','202','203','204-depth11','rational','accurate','accurate_261','accurate_278','accurate-Ginfinf128','canonical','sparse-nnz616','sparse-nnz616-depth6','sparse-nnz624']
folder=Path('sources/PLinOpt-71b7356')

def fetch():
 folder.mkdir(exist_ok=True)
 def one(args):
    n,t=args;name=f'4x4x4_48_{n}_{t}.slp';path=folder/name
    if not path.is_file():
        u=f'https://raw.githubusercontent.com/jgdumas/plinopt/{SHA}/data/{name}'
        with urlopen(u,timeout=18) as c:b=c.read()
        path.write_bytes(b)
    return name,hashlib.sha256(path.read_bytes()).hexdigest()
 with ThreadPoolExecutor(5) as pool:return dict(pool.map(one,itertools.product(CAT,['L','R','P'])))

def analyze():
 names={}
 for n in CAT:
    files=[folder/f'4x4x4_48_{n}_{t}.slp' for t in ('L','R','P')]
    try:
        C=[parse(p,i,j) for p,i,j in zip(files,[16,16,48],[48,48,16],strict=True)]
        A,B,P=[calc(T)[1] for T in C];Z=tensor_ok(A,B,P);W=[A,B,list(zip(*P))]
        factors=[]
        for r in zip(*W):
            v,s=zip(*(primitive(x) for x in r));factors.append((tuple(v),tuple(s),math.prod(s)))
        signature=Counter((k,q) for k,s,q in factors);nz=sum(sum(bool(a) for a in v) for X in W for v in X)
        costs=[sum(info(D).values()) for D in C]
        names[n]=dict(n=n,cost=sum(costs),slot_costs=costs,tensor_order=Z,nnz=nz,
           decomp_hash=hashlib.sha256(repr(sorted(signature.items())).encode()).hexdigest()[:16],weight_count=Counter(str(x[2]) for x in factors));
    except (AssertionError,ValueError,SyntaxError,KeyError) as e:
        names[n]=dict(n=n,error=str(e))
    print(n,names[n],flush=True)
 return names

if __name__=='__main__':
 H=fetch();N=analyze();Path('PUBLIC-STANDARD-CATALOG.json').write_text(json.dumps(dict(commit=SHA,hashes=H,variants=N),indent=2)+'\n')
