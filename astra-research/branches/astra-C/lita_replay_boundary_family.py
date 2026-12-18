"""Replay the fixed boundary indices of the standard even primary LITA family."""
import csv, gzip, hashlib, json, sys
from lita_triangle_bridge import try_bridge,tensor
from lita_exact_block_rank import read,write,BASE,OLD
from collections import Counter

def run(n,snaps,tab):
    d=n//2;R=(n**3+9*n*n+17*n)//3+4
    shape=(n-2,n,n);fmt='x'.join(map(str,shape));pr=R-16*d-1
    p=OLD/'schemes'/f'{fmt}_m{pr}_Q.txt.gz'
    if not p.exists():return dict(shape=shape,standard=pr,proved=pr-1,scheme_missing=True)
    dims,D=read(p);assert dims==shape and len(D)==pr
    first=pr-(26*d-58);inds=[first+j for j in [0,2,1,7,-4]]
    Q=[(D[i][0],D[i][3],D[i][1],D[i][2]) for i in inds]
    result=try_bridge(Q[:2],Q[2:4],Q[4:],Counter());assert len(result)==4 and tensor(Q)==tensor(result)
    new=[(w,b,c,a) for w,a,b,c in result]
    dead=set(inds);scheme=[v for j,v in enumerate(D) if j not in dead]+new
    o=BASE/f'{fmt}_m{len(scheme)}_triangle_bridge_Q.txt.gz';
    if o.exists():
        _,E=read(o);assert E==scheme
    else:write(o,shape,scheme)
    public={n:r.get(shape) for n,r in snaps.items() if shape in r}
    csv_reference=tab.get(fmt,{}).get('reference')
    return dict(shape=shape,standard=pr,new=len(scheme),file=o.name, positions=inds, sha256_uncompressed=hashlib.sha256(gzip.open(o,'rb').read()).hexdigest(),public_direct=list(sorted(public.items())),public_reference_input=csv_reference)

if __name__=='__main__':
    raw=json.load(gzip.open(OLD/'baselines.json.gz','rt'))
    snaps={k:{tuple(t[:3]):t[3] for t in v} for k,v in raw['ranks'].items()}
    tab={z['format']:z for z in csv.DictReader(open(OLD/'results.csv'))}
    Z=[run(n,snaps,tab) for n in (list(map(int,sys.argv[1:])) or list(range(16,33,2)))];
    for r in Z:print(r,flush=True)
    with (BASE/'C-FMM-17-parametric-replay.json').open('x') as out:json.dump(Z,out,indent=2);out.write('\n')
