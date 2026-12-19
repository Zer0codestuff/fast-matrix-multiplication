"""Matched square-seed, anisotropic split, pad, and tile grammar for odd E43 arithmetic."""
from dataclasses import replace,asdict
from pathlib import Path
import sys,json,time,gzip,hashlib
from compare_E35_arithmetic_closure import A,auditable,multiply
HERE=Path(__file__).resolve().parent

def offered(cap):
    seen={};sources=[]
    for pat in ('E37-ODD-ROW-COMPLETION-n*.json','E39-DOUBLE-AB-ARITHMETIC-n*.json'):
        for p in sorted(HERE.glob(pat)):
            G=json.loads(p.read_text());shape=tuple(G['shape']);r=G['rank'];L=G['linear'];e0=G.get('compilation',G.get('selected',{}));Z=e0.get('direct');
            if not Z or max(shape)>cap:continue
            assert sum(Z)+r==L+shape[0]*shape[2],p.name
            rank_bulk=bool(G.get('selected_bulk'))
            new=not rank_bulk and any(G.get(k) for k in ('balanced_C','balanced_A','partial_balanced_A','compact_A_cubic','cube_pivots'))
            if rank_bulk:
                if 'archive' not in G:continue
                V=HERE/(G['archive'].removesuffix('.txt.gz')+'.verify.log')
                if not V.exists() or not V.stat().st_size:continue
                q=json.loads(V.read_text());assert q['rank']==r and q['violations']==0
            seed=A.Seed(tuple(sorted(shape)),r,L+shape[0]*shape[2],int(new),p.stem,p.name,shape,tuple(Z))
            q=(seed.shape,seed.rank,seed.augmented)
            if q not in seen or seed.S<seen[q].S:seen[q]=seed
    return list(seen.values())

def e51_seeds(cap):
    E=HERE.parent/'astra-E';out=[]
    for tag,P in [(False,E),(True,HERE)]:
        for p in sorted(P.glob('E51-ODD-SINGLE-DEFECT-ROW-COMPLETION-n*.json')):
            Z=json.loads(p.read_text());a,b,c=shape=tuple(Z['shape']);r=Z['rank']
            if max(shape)>cap:continue
            arithmetic=Z['compilation'];D=tuple(arithmetic['direct']);L=Z['linear'];assert sum(D)+r==L+a*c,p.name
            out.append(A.Seed(tuple(sorted(shape)),r,L+a*c,int(tag),('E51new-' if tag else 'E51ref-')+p.stem,p.name,shape,D))
            if tag:
                for G in Z.get('orientation_results',()):
                    shape=tuple(G['native_shape']);D=tuple(G['direct']);S=G['normalized_linear'];assert r+sum(D)==S
                    out.append(A.Seed(tuple(sorted(shape)),r,S,1,'E51orientation-'+str(G['output_phase'])+'-'+p.stem,p.name,shape,D))
    return out

def run(cap,b,e51=False):
    start=time.monotonic();base=[replace(s,augmented=0) for s in A.seeds(cap,True)+auditable(cap,False)+auditable(cap,True)]
    W=offered(cap);W+=e51_seeds(cap) if e51 else [];base.extend(s for s in W if not s.augmented);new=[s for s in W if s.augmented];raw=base+new;raw+=multiply(raw,cap);pool={u.tag:u for u in raw+list(A.inflate(raw,cap,True))}
    target=list(dict.fromkeys([s.shape for s in new if max(s.shape)<=cap]+[(14,14,21),(20,20,33),(22,22,37),(31,31,33),(32,64,66)]));target=[x for x in target if max(x)<=cap]
    out=A.run(cap,b,pool,target)
    t=[tuple(x['shape']) for x in out['top'][:10] if tuple(x['shape']) not in target]
    if t:out=A.run(cap,b,pool,target+t)
    J=dict(cap=cap,block=b,scope='same arithmetic grammar and all available earlier local E35/E43 arithmetic plus verified bulk'+(', also equivalent E51 reference and structured/rotated alternatives' if e51 else '')+'; alternative balanced/compact odd arithmetic only in contender. Different from adaptive rank-only closure; no timings.',native=[asdict(s) for s in new],results=out,seconds=time.monotonic()-start)
    (HERE/f'B-ODD-ARITHMETIC-MATCHED-cap{cap}-b{b}{"-E51" if e51 else ""}.json.gz').write_bytes(gzip.compress(json.dumps(J,separators=(',',':')).encode(),mtime=0))
    print({k:v for k,v in out.items() if k not in ('details','seed_gap')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),'--E51' in sys.argv)
