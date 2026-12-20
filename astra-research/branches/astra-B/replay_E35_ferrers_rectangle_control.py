"""Reproject the strongest one-defect C rectangle chart on the full fixed C staircase."""
from pathlib import Path
import gzip,json,sys
from E35_triangle_star_gamma_multi_pivot import run as rectangle
from E35_odd_triangle_star_potential_materialize import verify
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import load,read,normalize
from E35_odd_Cstar_ferrers_price import guillotine,old_geometric
from regroup_E35_band_matched import leaves

def run(d,profile,rectangle_s,rectangle_w):
    S=(2*d,2*d+1,2*d+1)
    Q=sorted(Path.cwd().glob(f'{S[0]}x{S[1]}x{S[2]}_m*_Q_B-E35-ODD-POTENTIAL-TRIANGLE-STAR-s{rectangle_s}-analytic-pairs-C-only-cohort-w{rectangle_w}-one-defect-gamma-multipivot-certificate.json'))
    if len(Q)!=1:
        rectangle(d,rectangle_s,rectangle_w,0,one_defect=True)
        Q=sorted(Path.cwd().glob(f'{S[0]}x{S[1]}x{S[2]}_m*_Q_B-E35-ODD-POTENTIAL-TRIANGLE-STAR-s{rectangle_s}-analytic-pairs-C-only-cohort-w{rectangle_w}-one-defect-gamma-multipivot-certificate.json'))
    assert len(Q)==1
    J=json.loads(Q[0].read_bytes())
    M=[set(),set(),{i*2*d+j for i,w in enumerate(profile)for j in range(w)}]
    assert all(set(J[k+'_holes'])<=D for k,D in zip('ABC',M))
    with gzip.open(J['physical']['archive'],'rt')as f:S0,n=load(f);T=list(map(read,f));assert len(T)==n and S0==S
    U=[]
    for w,V in T:
        X=tuple(normalize({i:v for i,v in W if i not in D})for W,D in zip(V,M))
        if all(q for q,_ in X):U.append((w*X[0][0]*X[1][0]*X[2][0],tuple(tuple(W)for _,W in X)))
    V,comp=compressed(U);rank=len(V)
    name='x'.join(map(str,S))+f'_m{rank}_Q_B-E35-CSTAR-FERRERS-RECTANGLE-REPROJECTION-s{rectangle_s}-w{rectangle_w}-profile'+'-'.join(map(str,profile))
    R=verify(S,V,name,M);L=leaves();control=guillotine(L,S[1],profile,S[2],S[0])
    D=dict(exact_original_rectangle=J['rank'],after_all_literal_hole_projection=len(U),after_common_pair=rank,guillotine=control,older_geometric=old_geometric(d,profile),source=Q[0].name,physical=R,C_holes=sorted(M[2]),comp=comp)
    Path(name+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k!='C_holes'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3]),int(sys.argv[4]))
