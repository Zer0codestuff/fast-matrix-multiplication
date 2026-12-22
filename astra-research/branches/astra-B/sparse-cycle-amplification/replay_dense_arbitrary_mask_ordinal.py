"""Independent ordinal matching replay: no edge colouring and no fictitious edges."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
import json
from replay_rr_product_palette import zadd,zscale,zmul

def run(N,n,d0,seed,style):
    rng=Random(seed);edges=set()
    for i,j in product(range(N),repeat=2):
        if style==0: good=((i+7*j)%17<3 or i<N//4 or j%7==0)
        elif style==1: good=(j>i and (j-i)%3==0) or (i*j%11==1) or i==j
        else:good=rng.randrange(9)<2 or i<4 or j<N//6
        if good:edges.add((i,j))
    clone_maps=[];clone_owner=[]
    for side in (0,1):
        orig=defaultdict(list)
        for e in sorted(edges):orig[e[side]].append(e)
        at={};who=[]
        for i,E in sorted(orig.items()):
            for k in range(0,len(E),d0):
                for e in E[k:k+d0]:at[e]=len(who)
                who.append(i)
        clone_maps.append(at);clone_owner.append(who)
    D=(max(map(len,clone_owner))+n-1)//n;T=n*D
    assert any(len(q)>len(set(q)) for q in clone_owner)
    slotmaps=[];owner=[]
    for who in clone_owner:
        p=list(range(T));rng.shuffle(p);slotmaps.append(p)
        src=who+[None]*(T-len(who));owner.append({divmod(p[i],D):src[i] for i in range(T)})
    cells=defaultdict(list)
    for e in sorted(edges):
        i,il=divmod(slotmaps[0][clone_maps[0][e]],D)
        j,jl=divmod(slotmaps[1][clone_maps[1][e]],D)
        cells[i,j].append(((i,il),(j,jl),e))
    assert sum(map(len,cells.values()))==len(edges)
    assert len({(i,j) for L in cells.values() for i,j,e in L})==len(edges)
    for L in cells.values():rng.shuffle(L)
    K=max(map(len,cells.values()))
    assert not all(len(cells[i,j])==K for i,j in product(range(n),repeat=2))
    def m2():return tuple(rng.randrange(-4,5) for _ in range(4))
    A=[(m2(),m2()) for i in range(N)];B=[(m2(),m2()) for j in range(N)]
    ZZ=((0,0,0,0),)*2
    AA={k:ZZ if v is None else A[v] for k,v in owner[0].items()}
    BB={k:ZZ if v is None else B[v] for k,v in owner[1].items()}
    assert all(AA[k] is A[v] for k,v in owner[0].items() if v is not None)
    assert all(BB[k] is B[v] for k,v in owner[1].items() if v is not None)
    macro=[[((i,i+t if i+t<n else i+t-n)) for i in range(n)] for t in range(n)]
    keys=set()
    for M in macro:
        for i,j in M:
            for ii,jj in M:
                if i!=ii:keys.update(((i,jj,0,0),(i,jj,1,0),(ii,j,0,0),(ii,j,0,1)))
    bank={((i,a),(j,b),x,y):zmul(AA[i,a][x],BB[j,b][y])
          for (i,j,x,y) in keys for a,b in product(range(D),repeat=2)}
    assert len(bank)==len(keys)*D**2
    seen={};uses=Counter();both_vary=0;placeholders=0;calc=0
    for M in macro:
        for lev in range(K):
            # No shared tag is required, and no dummy physical edge is used.
            L=[]
            for i,j in M:
                if lev<len(cells[i,j]):L.append(cells[i,j][lev])
                else:placeholders+=1
            if len({a[1] for a,b,e in L})>1 and len({b[1] for a,b,e in L})>1:both_vary+=1
            assert len({i[0] for i,j,e in L})==len({j[0] for i,j,e in L})==len(L)
            if not L:continue
            u=zadd(*(AA[i][0] for i,j,e in L));v=zadd(*(BB[j][0] for i,j,e in L))
            shared=zmul(u,v);calc+=1
            for i,j,e in L:
                priv=zmul(zadd(u,zscale(-1,AA[i][0]),AA[i][1]),
                           zadd(v,zscale(-1,BB[j][0]),zscale(-1,BB[j][1])))
                calc+=1
                corr=[]
                for ia,ja,ea in L:
                    if i==ia:continue
                    for a,b,x,y,sgn in ((i,ja,0,0,-1),(i,ja,1,0,1),(ia,j,0,0,-1),(ia,j,0,1,-1)):
                        key=(a,b,x,y);corr.append(zscale(sgn,bank[key]));uses[key]+=1
                got=zadd(shared,zscale(-1,priv),*corr)
                orig_i,orig_j=e
                assert owner[0][i]==orig_i and owner[1][j]==orig_j
                assert got==zadd(zmul(A[orig_i][0],B[orig_j][0]),zmul(A[orig_i][1],B[orig_j][1]))
                assert e not in seen;seen[e]=got
    assert set(seen)==edges and both_vary
    assert placeholders+len(edges)==n*n*K
    assert calc<=n*K+len(edges)
    return dict(N=N,macro=n,tags=D,clone_counts=list(map(len,clone_owner)),
                exact_ordered_M2Z_targets=len(seen),maximum_cell_edges=K,
                zero_placeholders=placeholders,fictitious_physical_edges=0,
                matchings_where_both_left_and_right_tags_vary=both_vary,
                private_products=calc,paid_literal_bank=len(bank),used_literal_bank=len(uses))

if __name__=="__main__":
    r=[run(19,5,4,91,0),run(27,8,3,595,1),run(31,9,3,981,2)]
    print(r)
    (Path(__file__).parent/'DENSE-ARBITRARY-MASK-ORDINAL-REPLAY.json').write_text(json.dumps(r,indent=2)+'\n')
