"""Frame-independent screening of a five-product bridge subsum."""
from pathlib import Path
import itertools as it,json
import collections as co
import sympy as sp
from fmm_a1445_exact_finite_flip_breakpoints import read

def ranks_by_domain(V):
    P=sp.SparseMatrix(36,len(V),{(int(i),j):v for j,u in enumerate(V)for i,v in u.items()})
    return P.to_DM().rank()

def main():
    H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
    G=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())['packets']
    assert len(G[-1])==1
    J=G[-1][0];A=set(it.chain.from_iterable(G[:7]));B=set(it.chain.from_iterable(G[7:14]));assert len(A)==len(B)==10
    # Pair bank even larger than we need: simultaneously admits every independent
    # GL2 basis in the designated disjoint packets, with all products included.
    grids=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        C=[(i,j)for g in G for i in g for j in g] # more columns than necessary, remove h-th shared packets
        C2=[]
        for g in G:
            sig=lambda i:tuple((k,v/next(iter(T[i][h].values())))for k,v in sorted(T[i][h].items()))
            if len({sig(i)for i in g})==1:
                C2.extend((i,j)for i in g for j in g)
            else:C2.extend((i,i)for i in g)
        D=sp.SparseMatrix(1296,len(C2),{(36*r+s,k):u*v for k,(i,j)in enumerate(C2)for r,u in T[i][a].items()for s,v in T[j][b].items()})
        grids.append([D.to_DM().rank(),len(C2)])
    assert all(a==b for a,b in grids),grids
    signature=co.Counter();live=co.defaultdict(list)
    Gid={i:j for j,g in enumerate(G)for i in g}
    Hm={j:next((h for h in range(3)if ranks_by_domain([T[i][h]for i in g])==1),None)for j,g in enumerate(G)if len(g)>1}
    print('grid',grids,'Hm',Hm,flush=True)
    for I in it.combinations(sorted(A|B),4):
        I=(*I,J);parts=tuple(sorted(co.Counter(Gid[i]for i in I).items()));a=sum(i in A for i in I)
        cells=[];kill=False
        for h in range(3):
            V=[];d=0
            for j,n in parts:
                g=G[j];fix=(len(g)==n or Hm.get(j)==h)
                u=[T[i][h]for i in (set(g)&set(I) if fix else g)]
                V+=u;d+=ranks_by_domain(u) if (fix and len(u)>1) else len(u)
            r=ranks_by_domain(V)
            cells.append([r,d])
            # If r=d and a packet selected two on their shared mode, they
            # already repeat, so not 5 independent factors.
            if r==d and all(not (n==2 and Hm.get(j)==h)for j,n in parts):kill=True
        if kill:signature['direct',a]+=1
        else:
            signature['live',a]+=1;live[parts].append(dict(ids=I,cells=cells,side_a=a))
    R=dict(grids=grids,signatures={f'{a}/{v}':z for (a,v),z in sorted(signature.items())},live=[dict(parts=g,items=f)for g,f in live.items()])
    with Path('FMM-A1517-native-bridge-packet-bases-result.json').open('x')as file:json.dump(R,file,indent=2)
    print(R['signatures'],'live unique',len(live),flush=True)
if __name__=='__main__':main()
