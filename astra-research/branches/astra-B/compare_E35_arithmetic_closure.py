"""E35 costs vs the complete same-grammar pinned exact arithmetic portfolio."""
from dataclasses import replace,asdict
from pathlib import Path
from itertools import permutations
import sys,json,gzip,math,hashlib,time
import arithmetic_crop_split as A

HERE=A.HERE

def auditable(N, literal=False):
    out=[]
    for p in sorted(HERE.glob('E35-ODD-STEINER-*.json')):
        X=json.loads(p.read_text());a,b,c=shape=tuple(X['shape']);r=X['products'];ell=X['precise_operations'][0]['linear'] if literal else X['linear_upper']
        if max(shape)>N:continue
        B=X['precise_operations'][0] if literal else (X.get('best') or min(X['precise_operations'],key=lambda x:x['linear']));D=[sum(V.values()) for V in B['direct']]
        D[-1]+=B['output_unscale'];assert sum(D)+r==ell+a*c
        out.append(A.Seed(tuple(sorted(shape)),r,ell+a*c,0 if literal else 1,('LITERAL-'+p.stem if literal else p.stem),p.name,shape,tuple(D)))
    if literal:return out
    for p in sorted(HERE.glob('E35-ODD-ADJOINT-*.json')):
        X=json.loads(p.read_text());a,b,c=shape=tuple(X['shape']);r=X['rank'];ell=X['new_best']
        if max(shape)<=N and X['improvement']>0:
            out.append(A.Seed(tuple(sorted(shape)),r,ell+a*c,1,p.stem,p.name,shape,None))
    return out

def multiply(raw,cap):
    res=[]
    # Apply the same mutually available two small exact leaves to BOTH sides.
    for w in raw:
        for n,r,D,tag in ((2,7,(4,4,4),'W2'),(4,48,(55,57,57),'D48')):
            if n*max(w.shape)>cap:continue
            v=(tag,(n,)*3,r,D,tag);shape=tuple(n*i for i in w.native_shape);q=w.rank*r
            if w.direct:
                pool=[]
                for p in ((0,1,2),) if n==2 else permutations(range(3)):
                    _,Q,L=A.pure_kron((w.tag,w.native_shape,w.rank,w.direct,w.source),v,p);assert Q==q
                    pool.append(L)
                L=min(pool,key=sum);S=q+sum(L)
            else:
                # Inner-first everywhere with symmetric input area n².
                L=None;S=n*n*(w.S-w.rank)+w.rank*sum(D)+q
            res.append(A.Seed(tuple(sorted(shape)),q,S,w.augmented,tag+'-'+w.tag,w.tag+' ⊗ '+tag,shape,L))
    return res

def run(cap,b=1):
    t0=time.monotonic();base=[replace(s,augmented=0) for s in A.seeds(cap,True)]+auditable(cap,True)
    new=auditable(cap);print('new',len(new),[(x.shape,x.rank,x.S-x.native_shape[0]*x.native_shape[2]) for x in new],flush=True)
    raw=base+new;raw+=multiply(raw,cap);pool={u.tag:u for u in raw+list(A.inflate(raw,cap,True))}
    targets=[(32,32,33),(37,47,51),(64,64,66),(96,96,99),(128,128,132),(148,156,156),(182,187,188),(190,195,196),(198,203,204),(200,204,204),(210,224,225),(210,240,240)]
    targets=list(dict.fromkeys(t for t in (targets+[s.shape for s in new]) if max(t)<=cap))
    output=A.run(cap,b,pool,targets)
    top=[x['shape'] for x in output['top'][:6] if x['shape'] not in targets]
    if top:output=A.run(cap,b,pool,[*targets,*top])
    out=dict(cap=cap,scalar_block=b,comparison='pinned exact arithmetic seeds including prior E12/E20/B60/C26-C27 and literal odd gauges of the SAME rank; both sides padded/split, may append W2/D48 and anisotropic classical tiles',
             ranking='total scalar operations including bilinear products, signs and copies free',native_odd_seeds=[asdict(x) for x in new],pool={k:asdict(u) for k,u in pool.items() if u.augmented},
             source_arithmetic_dp_sha256=hashlib.sha256((HERE/'arithmetic_crop_split.cpp').read_bytes()).hexdigest(),results=output,seconds=time.monotonic()-t0)
    (HERE/f'E35-ODD-ARITHMETIC-CLOSURE-{cap}-b{b}.json.gz').write_bytes(gzip.compress((json.dumps(out,separators=(',',':'))+'\n').encode(),mtime=0))
    print({k:v for k,v in output.items() if k not in ('details','seed_gap')},flush=True)
    for q in output['details']:
        if q['norm']<q['reference'] or q['shape'] in ((198,203,204),(200,204,204)):
            print({k:v for k,v in q.items() if k!='witness'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 1)
