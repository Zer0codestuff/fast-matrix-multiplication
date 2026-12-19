"""Pinned direct and composite small children of exact E49 9764 and 10294."""
from pathlib import Path
from sympy import Matrix
import hashlib,json,subprocess,sys
import materialize_B_E35_76_nested_public_leaves as B
import export_B_public_band_leaves as X
HERE=Path(__file__).resolve().parent;E=HERE.parent/'astra-E';ROOT=HERE.parents[2];PIN='5409bc96ac7af970e59cacd66c7bc1a17c6e843f'
def run(all=False):
 J={};L={};G={(9,12,17):1120}
 if all:G.update({(9,12,19):1241,(9,18,19):1726})
 for m in json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']:
    S=tuple(m['format']);r=m['rank'];
    if G.get(S)!=r:continue
    url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+m['path'];f='x'.join(map(str,S))+f'_r{r}-Orly-public-source.json';p=HERE/f
    if not p.exists():
        data=subprocess.check_output(['curl','-fsSL','--max-time','35',url]);assert hashlib.sha256(data).hexdigest()==m['sha256'];p.write_bytes(data)
    X.SOURCES[f]=m['sha256'],url;Q=X.go(f);L[S]=Q['archive'];J[Q['archive']]=Q
 H,_=B.Smirnov40();Z=B.cat('known/section4/3x3x4-r29-perminov_cr92_cn134_ZT_reduced-199f3fe.json');K=B.kron(B.orient(H,(3,3,6)),B.orient(Z,(3,4,3)));T=B.emit(*K,'lambda-E49-kron40x29');assert T['rank']==1160 and tuple(T['shape'])==(9,12,18);L[(9,12,18)]=T['archive'];J[T['archive']]=T
 L[(9,17,18)]='9x17x18_m1564_Q_B-pinned-band-leaf.txt.gz';L[(9,18,18)]='9x18x18_m1600_Q_B-C-lower76-anchor-E49-9x18x18.txt.gz'
 V=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[0];file=V['source']['file'];S,T=B.cat(file,True)
 M=[(((9,9),(18,12),(18,17)),9764,[0,0,0])];
 if all:M.append((((9,9),(18,12),(19,18)),10294,[0,0,3]));
 results=[]
 for W,r,flags in M:
    H=[Matrix(V['flags'][j][1][h][1])for j,h in enumerate(flags)];I=[W0.inv()for W0 in H]
    O=B.from_matrices(S,[tuple(I[j]*X0[j]*H[(j+1)%3]for j in range(3))for X0 in T]);Q=B.compose(*O,W,L,'lambda-E49-unequal',r);assert Q['rank']==r;Q.update(outer_source=file,flags=flags);J[Q['archive']]=Q;results.append(Q['archive'])
 out=[]
 for p in set(L.values())|set(results):
    a=Path(p);q=a.with_name(a.name.removesuffix('.txt.gz')+'.verify.log')
    if not q.exists():q.write_text(subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',p],text=True))
    R=json.loads(q.read_text());assert R['violations']==0;out.append(dict(archive=p,**R));print(p,R,flush=True)
 (HERE/'B-E35-LAMBDA-E49-ORDINARY-9764-10294.json').write_text(json.dumps(dict(provenance=J,results=results,exact=out),indent=2)+'\n')
if __name__=='__main__':run('--all' in sys.argv[1:])
