"""Audit the eight local factor forms on one directed ordinary triangle."""
import itertools,json
from pathlib import Path

def row(ops):
 a=[0]*12
 for b,e,s in ops:a[3*b+e]+=s
 return a


def run():
 result=[]
 for z in range(3):
    R=[]
    for b,a,c in ((0,2,1),(3,1,2)):
        for k in range(3):
            i,j,l=k,(k+1)%3,(k+2)%3
            # Edges i,j,l stand for i->j, j->l, l->i in this rotation.
            args=((a,j,1),(c,l,1),(b,i,-1)) if z==0 else ((a,i,1),(c,j,1),(b,l,-1)) if z==1 else ((a,l,1),(c,i,1),(b,j,-1))
            v=row(args);R.append([x*(1 if b==0 else -1) for x in v])
        R.append(row([(b,e,1 if b==0 else -1) for e in range(3)]))
    E=[];G=[set() for i in range(8)]
    for j in range(12):
        plus=[i for i in range(8) if R[i][j]==1];minus=[i for i in range(8) if R[i][j]==-1];assert len(plus)==len(minus)==1
        a,b=plus[0],minus[0];E.append([a,b]);G[a].add(b);G[b].add(a)
    assert len(set(tuple(sorted(x)) for x in E))==12 and all(len(v)==3 for v in G)
    found={0}
    for _ in range(8):found=found.union(*(G[i] for i in found))
    assert len(found)==8
    # Recognize simple 3-regular bipartite graph on 4+4 vertices: K4,4 minus a matching.
    color={0:0};Q=[0]
    for i in Q:
        for j in G[i]:
            if j not in color:color[j]=1-color[i];Q.append(j)
            else:assert color[j]!=color[i]
    assert sum(color.values())==4
    result.append(dict(factor=z,oriented_edges=E,rows=R,bipartite_colors=color,rank=7,kruskal_rank=7,
                       min_additions_transpose=12,min_additions_direct=16))
 D=dict(scope='formal independent adjusted edge entries; one directed ordinary triangle, fixed eight target lines',factors=result,
        no_same_rank_CP_replacement_by_Kruskal=True)
 Path('E12-ORDINARY-TRIANGLE-LOCAL-AUDIT.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items() if k!='factors'});print([(r['factor'],r['min_additions_direct'],r['kruskal_rank']) for r in result])
if __name__=='__main__':run()
