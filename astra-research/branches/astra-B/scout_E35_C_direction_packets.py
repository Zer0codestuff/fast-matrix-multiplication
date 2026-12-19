"""Rank-one packet inventory in one-defect C, both projective directions."""
from collections import defaultdict,Counter
from pathlib import Path
import sys,json,gzip
from materialize_E35_one_defect_double_staircase import load,read,factor

def run(names):
 J=[]
 for name in names:
    p=Path(name);Tags=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json').read_text());A=[defaultdict(list),defaultdict(list)]
    with gzip.open(p,'rt')as f:
        S,r=load(f)
        for j,ln in enumerate(f):
            X=read(ln)[1][2];Z=factor(X,S[0])
            if Z:
                for k,v in enumerate(Z):A[k][v].append((Z[1-k],Tags[j]))
    def rep(D):
        rows=[]
        for q,G in sorted(D.items(),key=lambda z:(-len(z[1]),z[0]))[:25]:
            cuts=Counter((k,r)for v,(k,j,r)in G);rows.append(dict(ray=q,n=len(G),complement=len({v for v,T in G}),main_counts={f'{k}.{r}':n for (k,r),n in cuts.most_common()},examples=G[:3]))
        return rows
    R=dict(shape=S,rank=r,source=p.name,left=rep(A[0]),right=rep(A[1]));J.append(R)
    print(S,'fixed left',[(x['n'],x['ray'],x['main_counts'])for x in R['left'][:5]],'fixed right',[(x['n'],x['ray'],x['main_counts'])for x in R['right'][:5]],flush=True)
 Path('B-E35-ONE-DEFECT-C-DIRECTION-PACKETS.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1:])
