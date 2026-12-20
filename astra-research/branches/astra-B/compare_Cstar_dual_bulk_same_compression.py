"""Both exact d14 dual-half circuits receive the identical post-compressor."""
from pathlib import Path
import gzip,json
from E35_odd_triangle_star_potential_materialize import verify
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import load,read
from regroup_E35_band_matched import leaves

def run():
    old,=Path.cwd().glob('28x29x29_m8850_Q_B-E35-ODD-CSTAR-FERRERS-*-jointA-certificate.json')
    new,=Path.cwd().glob('28x29x29_m8326_Q_B-E35-CSTAR-HALF-COLOUR-NONLOCAL-GRAPH-*-dual-LITA-inner-certificate.json')
    A,B=[json.loads(p.read_bytes())for p in (old,new)];S=tuple(A['shape']);assert S==tuple(B['shape'])
    M=[set(A[k+'_holes'])for k in 'ABC'];D=[]
    for J,what in ((A['physical'],'local'),(B['archive'],'bulk')):
        with gzip.open(J['archive'],'rt')as f:S0,n=load(f);U=list(map(read,f));assert S0==S and n==len(U)
        V,comp=compressed(U);r=len(V)
        p=Path(J['archive']).name.replace(f'_m{n}_',f'_m{r}_').removesuffix('.txt.gz')+'-same-compressed'
        C=verify(S,V,p,M);D.append(dict(original=n,rank=r,compression=comp,physical=C,kind=what))
    m=12;w=24;n=S[1];L=leaves()
    split0=L[tuple(sorted((S[0]-w,n,n)))]+L[tuple(sorted((w-m,n,n-m-1)))]+L[tuple(sorted((m,n-2*m,n-m-1)))]
    J=dict(shape=S,method=D,same_literal_masks=[sorted(X)for X in M],exact_matched_saving=D[0]['rank']-D[1]['rank'],ordinary_three_row_group_split_bound=split0,scope='same raw physical basis A and C masks and same exact compressor; split is a separate available upper bound and may dominate')
    Path('B-E35-CSTAR-DUAL-HALF-d14-MATCHED-COMPRESSED-AND-SPLIT.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='same_literal_masks'},flush=True)
if __name__=='__main__':run()
