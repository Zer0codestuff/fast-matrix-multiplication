#!/usr/bin/env python3
"""Materialize the strongest measured unpaired controls independently of ragged aggregation."""
from crop_controls import *
def main():
    D=load();J=json.loads((H/'adaptive-odd-matched.json').read_text());out=[]
    for n in list(map(int,sys.argv[1:]))or [19,21,23,25]:
        q=J[str(n)]
        if n==25:
            A,L=square_source(5,D);T=kron(A,A);F=[tuple(sparse(x)for x in r)for r in zip(*T,strict=True)]
            history=dict(type='integer tensor product',sources=[L,L],before_merge=len(F))
        else:
            P=q['recipe'];Z=parse(next(r for r in D if r['file']==P['outer_file']))
            F=[];hist=[]
            for j,s in enumerate(P['child_widths']):
                X=coef(n,tuple(y[j]for y in Z),P['widths'],s)
                if tuple(s)==(11,11,11):
                    L,l=lita11();a=dict(source='Khoruzhii public integral rank 872',SHA256=l)
                else:L,a=leaf(tuple(s),D)
                v=ordinary(X,L);F+=v;hist.append(dict(shape=s,products=len(v),source=a))
            history=dict(type='unpaired integral rectangular clipping',recipe=P,children=hist,before_merge=len(F))
        assert len(F)==q['best']
        # Apply the same exact merging criterion as the candidate before comparison.
        Z=fused([(1,z)for z in F if all(z)]);F=[tuple({i:q*v if a==2 else v for i,v in t0}for a,t0 in enumerate(t))for q,t in Z]
        C=check(n,F)
        z=dict(n=n,rank=len(F),comparison=history,exact=C,factors=[[[[i,v]for i,v in sorted(t.items())]for t in u]for u in F])
        file=H/f'control-unpaired-{n}-m{len(F)}.json.gz';file.write_bytes(gzip.compress((json.dumps(z,separators=(',',':'))+'\n').encode(),mtime=0))
        out.append(dict(n=n,rank=len(F),file=file.name,sha256=sh(file),exact=C,control=history))
        print(out[-1],flush=True)
    file=H/'matched-controls-replay.json';file.write_text(json.dumps(out,indent=2)+'\n');print(file,sh(file),flush=True)
if __name__=='__main__':main()
