"""Exact end-to-end clone/fibre/colour/padding replay for arbitrary prescribed masks."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from random import Random
import json
from replay_rr_product_palette import zadd,zscale,zmul

def perfect(E,D):
    # Left-to-right augmentations in the support of a regular multigraph.
    adj=[sorted(j for j in range(D) if E[i,j]>0) for i in range(D)]
    mate={}
    def dfs(i,seen):
        for j in adj[i]:
            if j in seen:continue
            seen.add(j)
            if j not in mate or dfs(mate[j],seen):
                mate[j]=i;return True
        return False
    for i in range(D):assert dfs(i,set())
    return {i:j for j,i in mate.items()}

def build(n, macro, d0, seed, kind):
    rng=Random(seed);base=set()
    for i,j in product(range(n),repeat=2):
        if kind==0: good=(i<n//3 and j+2<n) or (j<n//4 and i+1<n) or ((i+2*j)%7==0)
        elif kind==1:good=(i+j<n//2) or ((2*i+j)%5==0) or (i==j)
        else:good=rng.randrange(5)==0 or i<2 or j<n//5
        if good:base.add((i,j))
    assert base
    by=[defaultdict(list),defaultdict(list)]
    for i,j in sorted(base):
        by[0][i].append((i,j));by[1][j].append((i,j))
    clone_rows=[];clone_cols=[];assigned=[]
    for rr in (0,1):
        cs=[];ev={}
        for i,E in sorted(by[rr].items()):
            for k in range(0,len(E),d0):
                qq=len(cs);cs.append(i)
                for e in E[k:k+d0]:ev[e]=qq
        assigned.append(ev)
        if rr:clone_cols=cs
        else:clone_rows=cs
    clones=[clone_rows,clone_cols]
    assert any(len(C)>len(set(C)) for C in clones)
    P=(max(map(len,clones))+macro-1)//macro; total=macro*P
    localmaps=[]; original=[]
    for rows in clones:
        L=rows+[None]*(total-len(rows));o=list(range(total));rng.shuffle(o)
        localmaps.append(o)
        J={divmod(p,P):L[i] for i,p in enumerate(o)};original.append(J)
    cells={}
    for e in base:
        bi,li=divmod(localmaps[0][assigned[0][e]],P)
        bj,lj=divmod(localmaps[1][assigned[1][e]],P)
        at=(bi,bj,li,lj)
        assert at not in cells;cells[at]=e
    assert len(cells)==len(base)
    assert {e for e in cells.values()}==base
    zdeg=Counter()
    for a,b,i,j in cells:zdeg[0,a,b,i]+=1;zdeg[1,a,b,j]+=1
    Delta=max(zdeg.values());assert Delta<=P
    perms={};check={}
    fict=Counter()
    for a,b in product(range(macro),repeat=2):
        X=Counter({(i,j):1 for i,j in product(range(P),repeat=2) if (a,b,i,j) in cells})
        left=[i for i in range(P) for _ in range(Delta-sum(X[i,j] for j in range(P)))]
        right=[j for j in range(P) for _ in range(Delta-sum(X[i,j] for i in range(P)))]
        assert len(left)==len(right);rng.shuffle(right)
        for i,j in zip(left,right,strict=True):X[i,j]+=1;fict[a,b,i,j]+=1
        for color in range(Delta):
            E=perfect(X,P);perms[a,b,color]=E
            for i,j in E.items():X[i,j]-=1
        assert not any(X.values())
        for color in range(Delta):
            for i,j in perms[a,b,color].items():check[a,b,i,j]=color
    assert all(key in check for key in cells)
    def mat():return tuple(rng.randrange(-3,4) for _ in range(4))
    A=[(mat(),mat()) for _ in range(n)];B=[(mat(),mat()) for _ in range(n)]
    zz=((0,0,0,0),)*2
    AA={k:zz if x is None else A[x] for k,x in original[0].items()}
    BB={k:zz if x is None else B[x] for k,x in original[1].items()}
    # There is no charge for using the same input data in multiple clones.
    assert all(AA[tag] is A[i] for tag,i in original[0].items() if i is not None)
    assert all(BB[tag] is B[i] for tag,i in original[1].items() if i is not None)
    T=range(macro)
    matchings=[[(i,(i+j)%macro) for i in T] for j in T]
    keys=set()
    for ls in matchings:
        for i,j in ls:
            for ii,jj in ls:
                if i!=ii:keys.update(((i,jj,0,0),(i,jj,1,0),(ii,j,0,0),(ii,j,0,1)))
    bank={((i,a),(j,b),x,y):zmul(AA[i,a][x],BB[j,b][y])
          for (i,j,x,y) in keys for a,b in product(range(P),repeat=2)}
    assert len(bank)==len(keys)*P*P
    seen={};full_count=0;products0=0; used=Counter()
    for ls in matchings:
        for color,tag in product(range(Delta),range(P)):
            L=[((i,tag),(j,perms[i,j,color][tag])) for i,j in ls]
            LA=zadd(*(AA[i][0] for i,j in L));LB=zadd(*(BB[j][0] for i,j in L))
            full=zmul(LA,LB);products0+=1
            for u,v in L:
                priv=zmul(zadd(LA,zscale(-1,AA[u][0]),AA[u][1]),zadd(LB,zscale(-1,BB[v][0]),zscale(-1,BB[v][1])))
                products0+=1
                cor=[]
                for uu,vv in L:
                    if u==uu:continue
                    for a,b,x,y,s in ((u,vv,0,0,-1),(u,vv,1,0,1),(uu,v,0,0,-1),(uu,v,0,1,-1)):
                        key=(a,b,x,y);cor.append(zscale(s,bank[key]));used[key]+=1
                out=zadd(full,zscale(-1,priv),*cor)
                assert out==zadd(zmul(AA[u][0],BB[v][0]),zmul(AA[u][1],BB[v][1]))
                full_count+=1
                pos=(u[0],v[0],u[1],v[1])
                # Keep exactly one certified owner even if colour completion
                # created a duplicate of an original physical pair.
                if pos in cells and check[pos]==color:
                    e=cells[pos];assert e not in seen;seen[e]=out
    assert full_count==macro*macro*P*Delta
    assert products0==(macro+1)*macro*P*Delta
    assert set(seen)==base
    for i,j in base:assert seen[i,j]==zadd(zmul(A[i][0],B[j][0]),zmul(A[i][1],B[j][1]))
    return dict(N=n,macro=macro,E=len(base),degree_hint=d0,
                left_clone_count=len(clone_rows),right_clone_count=len(clone_cols),tags=P,Delta=Delta,
                padded_output_multiplicity=full_count,fictitious_added_multiedges=sum(fict.values()),
                block_duplicate_positions=sum(1 for pos,k in fict.items() if k+(pos in cells)>1),
                exact_ordered_M2Z_targets=len(seen),private_products=products0,
                paid_literal_bank=len(bank),used_literal_bank=len(used))

if __name__=="__main__":
    r=[build(16,4,3,111,0),build(23,5,4,187,1),build(31,8,2,918,2)]
    print(r)
    (Path(__file__).parent/'DENSE-ARBITRARY-MASK-NEAR-ONE-REPLAY.json').write_text(json.dumps(r,indent=2)+'\n')
