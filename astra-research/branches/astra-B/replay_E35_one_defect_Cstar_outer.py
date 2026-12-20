"""Route exact C-star/one-defect leaves into the winning Strassen/Winograd wrappers."""
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as F
import gzip,json,sys,time,hashlib
from install_E51_column_aggregate import load,read
from scout_even_LITA_shared_star_outer import RULES,winograd_certificate,leaves
from E35_odd_triangle_star_potential_materialize import verify
from replay_B_C_lower_outer_hierarchy import run as replay

known={
 ((32,33,33),15330):'../astra-E/32x33x33_m15330_Q_odd_LITA_successive_defect_fill.txt.gz',
 ((32,32,33),14753):'../astra-E/32x32x33_m14753_Q_odd_LITA_successive_defect_fill.txt.gz',
 ((28,32,32),13658):'../astra-C/28x32x32_m13658_triangle_bridge_Q.txt.gz',
 ((29,32,32),13811):'../astra-C/29x32x32_m13811_triangle_bridge_Q.txt.gz',
 ((18,29,32),8965):'18x29x32_m8965_Q_B-C-lower76-CSTAR-CAP96-E49-NESTED.txt.gz',
 ((18,29,33),9204):'18x29x33_m9204_Q_B-C-lower76-CSTAR-CAP96-E49-NESTED.txt.gz',
 ((18,33,33),10152):'18x33x33_m10152_Q_B-C-lower76-CSTAR-CAP96-E49-NESTED.txt.gz',
 ((18,28,32),8610):'18x28x32_m8610_Q_B-C-lower76-CSTAR-CAP96-15bud2-plus-15bud3.txt.gz',
 ((18,28,33),8912):'18x28x33_m8912_Q_B-C-lower76-CSTAR-CAP96-E50-BALANCED-HK.txt.gz',

 ((30,31,31),12892):'30x31x31_m12892_Q_odd_LITA_successive_defect_fill.txt.gz',
 ((30,30,31),12381):'30x30x31_m12381_Q_odd_LITA_successive_defect_fill.txt.gz',
 ((27,30,30),11528):'../astra-C/27x30x30_m11528_triangle_bridge_Q.txt.gz',
 ((26,30,30),11384):'../astra-C/26x30x30_m11384_triangle_bridge_Q.txt.gz',
 ((15,30,31),7426):'15x30x31_m7426_Q_B-pinned-band-leaf.txt.gz',
 ((15,26,31),6557):'15x26x31_m6557_Q_B-pinned-band-leaf.txt.gz',
 ((22,23,23),5700):'22x23x23_m5700_Q_odd_LITA_successive_defect_fill.txt.gz',
 ((19,22,22),4876):'../astra-C/19x22x22_m4876_triangle_bridge_Q.txt.gz',
}
def project(stem,masks,extra):
    p=Path(stem);J=json.loads(p.read_bytes());S=tuple(J['shape']);old=[set(J[g+'_holes'])for g in 'ABC'];assert not old[0];M=[]
    # All actual high corners are two-level tail rectangles. Move the
    # local prefix mask to the respective joint suffix, using one common
    # long-axis permutation for both B and C.
    def sizes(leg,mask):
        k=(leg+1)%3;return {x//S[k]for x in mask},{x%S[k]for x in mask}
    for l in range(3):
        q=(l+2)%3;R,C=sizes(l,old[l])[0],sizes(q,old[q])[1];w=len(R|C)
        assert not w or R|C==set(range(w))
        if not w:M.append(list(range(S[l])));continue
        big=S[l]-w
        M.append(list(range(big,S[l]))+list(range(big)))
    def conv(l,z):
        j=(l+1)%3;x,y=divmod(z,S[j]);return S[j]*M[l][x]+M[j][y]
    H=[{conv(i,x)for x in W}for i,W in enumerate(old)];assert all(A<=B for A,B in zip(H,masks,strict=True)),[len(A-B)for A,B in zip(H,masks,strict=True)]
    src=Path(J['physical']['archive'])
    with gzip.open(src,'rt')as f:
        X,r=load(f);assert X==S and r==J['rank'];U=[]
        for w,V in map(read,f):
            U.append((w,tuple(tuple(sorted((conv(i,j),v)for j,v in W))for i,W in enumerate(V))))
    sx=src.name.removesuffix('.txt.gz')+'-tail-'+extra
    Z=verify(S,U,sx,H);R=dict(shape=S,rank=r,source=str(src),source_certificate=stem,physical=Z,sha256_uncompressed=Z['sha256_uncompressed'],coordinate_permutations=M,**{v+'_holes':sorted(X)for v,X in zip('ABC',H,strict=True)})
    Path(sx+'-certificate.json').write_text(json.dumps(R,indent=2)+'\n');return sx,R

def run(target,leaf_catalog):
    base=Path(f'B-E35-ODD-C-ONLY-TRIANGLE-OUTER-ONE-DEFECT-cap{64 if max(target)<=64 else 96}-sources7-wide-v2.json')
    J=next(Y for Y in json.loads(base.read_text())['results']if tuple(Y['shape'])==target);W=J['widths'];d=max(map(max,W))//2;l=leaves()
    A=RULES if J['outer']=='Strassen'else winograd_certificate()['outer_signs'];A=[(a,b,(c[0],c[2],c[1],c[3]))for a,b,c in A];A=[[tuple((i//2,i%2)for i,v in enumerate(R)if v)for R in T]for T in A]
    paths=dict(known)
    P0=Path('B-E35-ODD-TRIANGLE-ONE-DEFECT-PRIOR-LEAF-PATHS.json')
    if P0.is_file():
        for r in json.loads(P0.read_bytes()):paths[tuple(sorted(r['shape'])),r['rank']]=r['file']
    expected=0;ori=[];rep=[];ns=[]
    for j,O in enumerate(A):
        ex=tuple(min(max(W[i][a]for a,b in O[i]),max(W[i][b]for a,b in O[i-1]))for i in range(3))
        h=[{a*ex[(i+1)%3]+b for a,b in product(range(ex[i]),range(ex[(i+1)%3])) if all(a>=W[i][u]or b>=W[(i+1)%3][v]for u,v in O[i])}for i in range(3)]
        if any(h):
            assert not rep and tuple(ex)==(2*d,2*d+1,2*d+1)
            sx,V=project(leaf_catalog,h,'x'.join(map(str,target)));n=V['rank']
            rep.append(dict(j=j,leaf=ex,rank=n,axis_to_native=[0,1,2],stem=sx))
        else:
            rx=tuple(sorted(ex));n=l[rx]
            if (rx,n)not in paths:
                raise ValueError(f'Exact provenance needed for {ex}/{n}')
            p=Path(paths[rx,n]);assert p.is_file();checkfile=p.with_name(p.name.removesuffix('.txt.gz')+'.verify.log')
            ns.append((ex,n,[str(p)]));ori.append(dict(leaf=j,source=str(p),rank=n,exact_log=str(checkfile) if checkfile.is_file()else None))
        expected+=n
    local=[]
    for f in Path('.').glob('*.json'):
        if not f.name.endswith('-outer-hierarchy.json'):continue
        try:X=json.loads(f.read_text())
        except Exception:continue
        if sorted(X.get('shape',[]))==sorted(target):local.append((X['rank'],f.name))
    old=min([J['control'],*(r for r,g in local)])
    V=dict(shape=target,widths=W,new=expected,old=old,gain=old-expected,outer=J['outer'],repairs=rep,other=ns,normal_exact_verification=ori,old_portfolio=dict(prices=J['control'],prior_verified=local,scout=base.name),symbolic_forecast=J['rank'])
    src='B-E35-ODD-C-ONLY-ONE-DEFECT-EXACT-OUTER-'+'x'.join(map(str,target))+'-INVENTORY.json'
    Path(src).write_text(json.dumps([V],indent=2)+'\n');print({k:v for k,v in V.items()if k!='normal_exact_verification'},flush=True)
    replay(target,src,'one-defect-C-only-triangle')
if __name__=='__main__':run(tuple(map(int,sys.argv[1:4])),sys.argv[4])
