"""Reproject the previous exact Winograd leaf onto all the newly claimed literal holes."""
from pathlib import Path
import gzip,json,time,sys
from itertools import permutations
from E35_odd_triangle_star_potential_materialize import verify
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import load,read,normalize
from compose_E20_exact_rectangular import permute
from replay_B_C_lower_outer_hierarchy import run as replay

def run(previous,new):
    t0=time.monotonic();O=json.loads(Path(previous).read_bytes());J=json.loads(Path(new).read_bytes());K=tuple(J['shape']);old0=O['leaves'];new0=J['leaves'];assert O['widths']==J['widths'] and O['source']==J['source']
    q=[j for j,(A,B)in enumerate(zip(old0,new0,strict=True))if A['source_hash']!=B['source_hash']];assert len(q)==1;q=q[0];A,B=old0[q],new0[q];S=tuple(A['local_shape']);assert tuple(B['local_shape'])==S
    def holes(X,k):
        return set(X.get('holes',{}).get(str(k),[]))
    M=[holes(B,k)for k in range(3)];assert all(holes(A,k)<=V for k,V in enumerate(M))
    src=Path(A['source'])
    with gzip.open(src,'rt')as f:s,r=load(f);U=list(map(read,f));assert r==len(U)
    s,U=permute((s,U),tuple(A['permutation']));assert s==S
    V=[]
    for w,Z in U:
        X=[normalize({i:v for i,v in W if i not in D})for W,D in zip(Z,M,strict=True)]
        if not all(c for c,_ in X):continue
        ww=X[0][0]*X[1][0]*X[2][0];V.append((w*ww,tuple(tuple(W)for _,W in X)))
    V0,n0=compressed(V);r1=len(V0)
    stem='x'.join(map(str,S))+f'_m{r1}_Q_B-E35-ONE-DEFECT-TRIANGLE-OLD-CLOWER-MATCHED-PROJECTION'
    F=verify(S,V0,stem,M);D=dict(shape=S,rank=r1,prior=r,exact_unmerged=len(V),original=previous,challenger=new,physical=F,sha256_uncompressed=F['sha256_uncompressed'],compression=n0,seconds=time.monotonic()-t0,**{v+'_holes':sorted(X)for v,X in zip('ABC',M,strict=True)})
    Path(stem+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n')
    p0=Path(J['exact_inventory']);G=json.loads(p0.read_bytes());n=G[0];total=O['rank']-r+r1
    n.update(new=total,old=O['rank'],gain=O['rank']-total,repairs=[dict(j=q,leaf=S,rank=r1,axis_to_native=[0,1,2],stem=stem)])
    f0='B-E35-ODD-C-ONLY-ONE-DEFECT-EXACT-OUTER-BEST-OLD-REPROJECTED-'+'x'.join(map(str,K))+'-INVENTORY.json';Path(f0).write_text(json.dumps(G,indent=2)+'\n')
    replay(K,f0,'one-defect-C-only-triangle-prior-reprojection')
    print(dict(target=K,new=J['rank'],matched_prior=total,gain=total-J['rank'],old_mask_counts=[len(holes(A,k))for k in range(3)],mask_counts=list(map(len,M)),prior_rank_before_reprojection=r,reprojected_rank=len(V),old_merged_rank=r1,new_leaf=B['rank']),flush=True)
if __name__=='__main__':run(*sys.argv[1:3])
