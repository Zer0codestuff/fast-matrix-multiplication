"""Resolve declared Orly leaves using the pinned SHA index and stock E35 source."""
from pathlib import Path
import hashlib,json,subprocess,sys
import export_B_public_band_leaves as X
from E35_odd_triangle_star_potential_materialize import verify
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize
from materialize_even_star_catalog53_children import PIN,ROOT

def export_stock(d,cuts,expected):
    n=2*d+1;t0=tuple(cuts);P,Q=rebase(n);Fill,S=explicit_completion(n,t0);S=tuple(S)
    source='x'.join(map(str,S))+f'_m{expected}_Q_B-E35-ODD-STOCK-FOR-CSTAR-OUTER'
    if Path(source+'.txt.gz').is_file():return source+'.txt.gz'
    D=[]
    for k in range(3):
        U,V=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False);R=rows(U);D.append([R(x)for x in V])
    U=[]
    for V in zip(*D,strict=True):
        if not all(V):continue
        X=[normalize(Z)for Z in V];wt=X[0][0]*X[1][0]*X[2][0];U.append((wt,tuple(tuple(A)for _,A in X)))
    assert len(U)==expected;R=verify(S,U,source,[[],[],[]]);print(R,flush=True);return R['archive']

def run():
    K={(15,27,31):6728,(9,22,23):2631,(9,19,23):2279,(9,17,20):1787,(9,21,21):2296}
    M=[]
    for r in json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']:
        S=tuple(r['format']);z=r['rank']
        if K.get(S)!=z:continue
        fn='x'.join(map(str,S))+f'_m{z}-Orly-Cstar-source.json';p=Path(fn);url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+r['path']
        data=p.read_bytes()if p.is_file()else subprocess.check_output(['curl','-fsSL','--max-time','35',url]);assert hashlib.sha256(data).hexdigest()==r['sha256'];p.write_bytes(data)
        X.SOURCES[fn]=r['sha256'],url;Y=X.go(fn);M.append(dict(shape=S,rank=z,file=Y['archive']));print(M[-1],flush=True)
    assert len(M)==len(K)
    for S,r,r0 in [((20,21,21),4462,(0,)),((20,20,21),4221,(0,1))]:
        M.append(dict(shape=S,rank=r,file=export_stock(S[0]//2,r0,r)))
    M.extend([dict(shape=(22,22,23),rank=5413,file='../astra-E/22x22x23_m5413_Q_odd_LITA_successive_defect_fill.txt.gz'),dict(shape=(17,20,20),rank=3753,file='../astra-C/17x20x20_m3753_triangle_bridge_Q.txt.gz'),dict(shape=(9,17,21),rank=1879,file='9x17x21_m1879_Q_B-pinned-band-leaf.txt.gz')])
    Path('B-E35-ODD-TRIANGLE-ONE-DEFECT-PRIOR-LEAF-PATHS.json').write_text(json.dumps(M,indent=2)+'\n')
if __name__=='__main__':run()
