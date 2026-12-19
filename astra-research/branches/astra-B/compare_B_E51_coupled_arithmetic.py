"""Matched scalar arithmetic portfolio: new exact coupled E51 witnesses only in contender."""
from dataclasses import replace,asdict
from pathlib import Path
import sys,json,time,gzip
from compare_E35_arithmetic_closure import A,auditable,multiply
from compare_B_odd_arithmetic_matched import offered,e51_seeds
HERE=Path(__file__).resolve().parent

def witness_seeds(cap):
    out=[]
    classes={}
    for p in sorted(HERE.glob('*_Q_B-E51-synthetic-C-ghost-*-certificate.json')):
        X=json.loads(p.read_text());a,b,c=shape=tuple(X['shape']);r=X['rank']
        if max(shape)>cap:continue
        proof=HERE/(X['archive'].removesuffix('.txt.gz')+'.verify.log')
        if not proof.exists() or not proof.stat().st_size:continue
        Q=json.loads(proof.read_text());assert Q['rank']==r and Q['shape']==list(shape) and Q['violations']==0
        new=int(bool(X.get('A_simultaneous_swaps')))
        D=X['linears_by_phase'];D=(D[0],D[1],D[2]+a*c-r);S=X['linear']+a*c;assert sum(D)+r==S
        O=[dict(native_shape=shape,direct=D,normalized_linear=S,output_phase=2),*X.get('orientation_results',())]
        for j,G in enumerate(O):
            D=tuple(G['direct']);S=G['normalized_linear'];shape=tuple(G['native_shape']);assert sum(D)+r==S and min(D)>=0
            tag=f'Bcoupled-{j}-{p.stem}';out.append(A.Seed(tuple(sorted(shape)),r,S,new,tag,p.name,shape,D))
    return out

def run(cap,blocks):
    tick=time.monotonic();base=[replace(s,augmented=0)for s in A.seeds(cap,True)+auditable(cap,False)+auditable(cap,True)+offered(cap)+e51_seeds(cap)]
    W=witness_seeds(cap);base.extend(s for s in W if not s.augmented);new=[s for s in W if s.augmented];assert new
    raw=base+new;raw+=multiply(raw,cap);pool={u.tag:u for u in raw+list(A.inflate(raw,cap,True))}
    target=list(dict.fromkeys([s.shape for s in new if max(s.shape)<=cap]+[(28,33,33),(29,33,33),(43,47,47),(58,66,66)]));target=[q for q in target if max(q)<=cap]
    Doc=dict(cap=cap,scope='same previous available arithmetic sources plus E51 C-only on both sides; contender adds exact coupled A/C and checked rotations, under same pad/split/classical and Kronecker grammar. No runtime or numerical stability inference.',contenders=[asdict(x)for x in new],blocks={})
    for b in blocks:
        out=A.run(cap,b,pool,target)
        t=[tuple(x['shape']) for x in out['top'][:6]if tuple(x['shape']) not in target]
        if t:out=A.run(cap,b,pool,target+t)
        print(b,out['improved'],out['volume'],out['total_normalized_saving'],out['top'][:3],flush=True);Doc['blocks'][b]=out
    Doc['secs']=time.monotonic()-tick
    (HERE/f'B-E51-COUPLED-ARITHMETIC-COMPARE-cap{cap}-b{"-".join(map(str,blocks))}.json.gz').write_bytes(gzip.compress(json.dumps(Doc,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
