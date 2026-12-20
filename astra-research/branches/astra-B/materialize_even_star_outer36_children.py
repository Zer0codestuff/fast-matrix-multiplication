"""Pinned direct rational children and exact adaptive Strassen witnesses."""
from pathlib import Path
import hashlib,json,subprocess,sys
import materialize_B_E35_76_nested_public_leaves as B
import export_B_public_band_leaves as X
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];PIN='5409bc96ac7af970e59cacd66c7bc1a17c6e843f'
def run():
 J={};L={};G={(9,13,17):1236,(9,13,18):1272,(2,14,31):616,(2,21,31):895}
 for m in json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']:
    S=tuple(m['format']);r=m['rank'];
    if G.get(S)!=r:continue
    url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+m['path'];f='x'.join(map(str,S))+f'_r{r}-Orly-public-source.json';p=HERE/f
    if not p.exists():
        data=subprocess.check_output(['curl','-fsSL','--max-time','35',url]);assert hashlib.sha256(data).hexdigest()==m['sha256'];p.write_bytes(data)
    X.SOURCES[f]=m['sha256'],url;Q=X.go(f);L[S]=Q['archive'];J[Q['archive']]=Q
 assert len(L)==len(G)
 L[(9,17,18)]='9x17x18_m1564_Q_B-pinned-band-leaf.txt.gz';L[(9,18,18)]='9x18x18_m1600_Q_B-C-lower76-anchor-E49-9x18x18.txt.gz'
 file='known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json';O=B.cat(file)
 R=[]
 for W,r in [(((9,9),(18,13),(18,17)),10108),(((9,9),(18,13),(18,18)),10216)]:
    Q=B.compose(*O,W,L,'even-star-next-E49',r);assert Q['rank']==r;Q.update(outer_source=file);J[Q['archive']]=Q;R.append(Q['archive'])
 out=[]
 for p in sorted(set(L.values())|set(R)):
    a=Path(p);q=a.with_name(a.name.removesuffix('.txt.gz')+'.verify.log')
    if not q.exists():q.write_text(subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',p],text=True))
    C=json.loads(q.read_text());assert C['violations']==0;out.append(dict(archive=p,**C));print(p,C,flush=True)
 (HERE/'B-EVEN-STARS-36-ORDINARY-E49-CHILDREN.json').write_text(json.dumps(dict(provenance=J,results=R,exact=out),indent=2)+'\n')
if __name__=='__main__':run()
