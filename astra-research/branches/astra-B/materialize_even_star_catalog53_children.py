"""Pinned direct rational children for the repeated masked 3×3×4 stencil."""
from pathlib import Path
from itertools import permutations
import hashlib,json,subprocess,sys,gzip,time
import export_B_public_band_leaves as X
from install_E51_column_aggregate import load,read,write
from compose_E20_exact_rectangular import output_block_split,permute
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];PIN='5409bc96ac7af970e59cacd66c7bc1a17c6e843f'
def run():
 t=time.monotonic();L={};G={(9,21,22):2388,(17,22,22):4674,(9,22,22):2541,(9,17,21):1879,(4,9,17):425}
 for m in json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']:
    S=tuple(m['format']);r=m['rank'];
    if G.get(S)!=r:continue
    url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+m['path'];f='x'.join(map(str,S))+f'_r{r}-Orly-public-source.json';p=HERE/f
    if not p.exists():
        data=subprocess.check_output(['curl','-fsSL','--max-time','35',url]);assert hashlib.sha256(data).hexdigest()==m['sha256'];p.write_bytes(data)
    X.SOURCES[f]=m['sha256'],url;Q=X.go(f);L[S]=Q;print(Q['archive'],flush=True)
 assert len(L)==len(G)
 T=[];src=['9x17x18_m1564_Q_B-pinned-band-leaf.txt.gz',L[(4,9,17)]['archive']];sz=[(9,17,18),(9,17,4)]
 for p,K in zip(src,sz,strict=True):
    with gzip.open(p,'rt')as f:S,r=load(f);U=list(map(read,f));assert len(U)==r
    T.append(permute((S,U),next(u for u in permutations(range(3))if tuple(S[i]for i in u)==K)))
 S,U=output_block_split(*T);assert(S,len(U))==((9,17,22),1989);stem='9x17x22_m1989_Q_B-EVEN-STAR-CATALOG53-BLOCK-SUM';h=hashlib.sha256()
 with gzip.GzipFile(filename=stem+'.txt.gz',mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):h.update(q);z.write(q)
    o=Sink();o.write(b'FMMQ1 9 17 22 1989\n');
    for w,V in U:write(o,w,V)
 Path('B-EVEN-CATALOG53-ORDINARY-SOURCES.json').write_text(json.dumps(dict(direct=list(L.values()),sum_leaf=dict(archive=stem+'.txt.gz',sha256_uncompressed=h.hexdigest(),components=src),seconds=time.monotonic()-t),indent=2)+'\n')
if __name__=='__main__':run()
