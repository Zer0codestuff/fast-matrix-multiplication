"""Apply the same certified common-leg pass as the reprojected rectangle control."""
import json,gzip,sys
from pathlib import Path
from E35_odd_triangle_star_potential_materialize import verify
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import load,read

def run(path):
    path=Path(path);J=json.loads(path.read_bytes());M=[set(J[k+'_holes'])for k in 'ABC']
    with gzip.open(J['physical']['archive'],'rt')as f:S,n=load(f);U=list(map(read,f));assert len(U)==n
    V,comp=compressed(U);r=len(V)
    p=Path(J['physical']['archive']).name.replace(f'_m{n}_',f'_m{r}_').removesuffix('.txt.gz')+'-same-compressed'
    F=verify(S,V,p,M)
    D=dict(rank=r,source=path.name,exact_precompression=n,compression=comp,physical=F,**{v+'_holes':sorted(X)for v,X in zip('ABC',M)})
    Path(p+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':run(sys.argv[1])
