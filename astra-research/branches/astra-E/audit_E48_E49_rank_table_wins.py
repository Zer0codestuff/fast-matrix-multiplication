"""Recompute every stored winning rank from the source masks and closed leaf table."""
from pathlib import Path
import json
from itertools import product
p=Path(__file__).resolve().parent
def run(N):
 F=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'))
 for name in ('expanded_astra','prior_project_plus_full_odd'):
    table=(p/f'E48-rank-table-{name}-adaptive-cap{N}.txt')
    ranks={h:int(r)for r,h in zip(table.read_text().split(),((a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)),strict=True)}
    J=json.load(open(p/f'E48-gauged-outer-{name}-cap{N}.json'))['winners']
    I=json.load(open(p/f'E49-strassen-unbalanced-{name}-d10-cap{N}.json'))['winners']
    n=0
    for X in J+I:
        if isinstance(X,dict):
            K=X['shape'];g=F[X['source_id']];r=g['source']['rank'];perm=X['permutation']
            d=X['small_widths'];e=[i+1 for i in d];idx=X['flags'];a=X['large_counts'];expected=X['leaf_profile'];wanted=X['gauged']
        else:
            c0,c1,c2,_,wanted,d0,d1,d2,i,*Y=X
            K=[c0,c1,c2];g=F[i];r=7;perm=list(range(3));d=[d0,d1,d2];e=[x-y for x,y in zip(K,d)];idx=Y[:3];a=[1]*3;expected=Y[3:]
        M=[g['flags'][j][k][i][0]for j,k,i in zip(perm,a,idx,strict=True)];P=[0]*8
        for t in range(r):
            z=sum(1<<j for j in range(3)if not ((1<<t)&M[j]));P[z]+=1
        assert P==expected,(K,g['source_id'],P,expected)
        T=sum(c*ranks[tuple(sorted(e[j]if z&(1<<j)else d[j]for j in range(3)))]for z,c in enumerate(P)if c)
        assert T==wanted and T>=K[1]*K[2],(K,T,wanted)
        n+=1
    print(name,len(J),len(I),n)
if __name__=='__main__':run(96)
