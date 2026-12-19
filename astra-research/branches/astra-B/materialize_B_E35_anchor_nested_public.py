"""Reproduce the two scoped E49 subleaves of the d17 partial anchor wrapper."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,time,subprocess
from sympy import Matrix
import materialize_B_E35_76_nested_public_leaves as B
import export_B_public_band_leaves as X
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';ROOT=HERE.parents[2]
F0={(9,14,18):1358,(9,16,18):1501,(9,17,18):1564,(9,14,17):1305}
PIN='5409bc96ac7af970e59cacd66c7bc1a17c6e843f'
def run():
 t0=time.monotonic();L={};J={}
 R=json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']
 for p in R:
    a=tuple(p['format'])
    if a not in F0 or p['rank']!=F0[a]:continue
    url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+p['path']
    n=f'{"x".join(map(str,a))}_r{p["rank"]}-Orly-public-source.json';dst=HERE/n
    if not dst.exists():
        data=subprocess.check_output(['curl','-fsSL','--max-time','25',url]);assert hashlib.sha256(data).hexdigest()==p['sha256'];dst.write_bytes(data)
    X.SOURCES[n]=p['sha256'],url;M=X.go(n);f=M['archive'];L[a]=f;J[f]=M
 f='../astra-E/16x16x9_m1380_Q_F21-inner.txt.gz';L[(9,16,16)]=f
 H,_=B.Smirnov40();Z=B.emit(*B.kron(B.orient(H,(3,3,6)),B.orient(H,(3,6,3))),'anchor-E49-9x18x18');assert Z['rank']==1600 and tuple(Z['shape'])==(9,18,18)
 Z.update(subleaf_exact_equations=B.cert(*H));L[(9,18,18)]=Z['archive'];J[Z['archive']]=Z
 m=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[0];file=m['source']['file'];S,T=B.cat(file,True)
 F=[Matrix(m['flags'][j][1][h][1])for j,h in enumerate((0,0,0))];I=[W.inv()for W in F]
 G=B.from_matrices(S,[tuple(I[j]*X0[j]*F[(j+1)%3]for j in range(3))for X0 in T]);sub=[]
 for W,r in [(((9,9),(18,16),(18,16)),10562),(((9,9),(18,14),(18,17)),10332)]:
    M=B.compose(*G,W,L,'anchor-public-E49',r)
    M.update(outer_source=file,outer_gauge_flags=[0,0,0]);sub.append(M)
 records=[]
 for f in [*L.values(),*(M['archive']for M in sub)]:
    out=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',f],text=True);Q=json.loads(out);assert Q['violations']==0
    q=Path(f).name.removesuffix('.txt.gz');(HERE/(q+'.verify.log')).write_text(out);records.append(dict(archive=f,**Q));print(f,Q,flush=True)
 O=dict(source_and_small_composition=J,nested=sub,exact=records,seconds=time.monotonic()-t0)
 (HERE/'B-E35-PARTIAL-ANCHOR-101877-NESTED-LEAVES.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v if k=='seconds'else [m['rank']for m in v]for k,v in O.items()if k in ('seconds','nested')},flush=True)
if __name__=='__main__':run()
