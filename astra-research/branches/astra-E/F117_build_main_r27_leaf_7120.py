from pathlib import Path
import hashlib,json
from F86_compile_five_stock_sources import exported
from compose_E20_exact_rectangular import pack,kron,permute,Smirnov40
from F04_materialize_grouped_outer import put
from five_cut_transport import ROOT
p=Path(__file__).parent
U,src=Smirnov40();f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results/ZT/5x5x10_m178_ZT.json';V=exported(f);assert V[0]==(5,5,10)and len(V[1])==178;d=p/'5x5x10_m178_Q_F117-primary.txt.gz';h0=put(d,V[0],178,iter(V[1]));
H,X=kron(U,permute(V,(0,2,1)));assert H==(15,30,30)and len(X)==7120;d0=p/'15x30x30_m7120_Q_F117-stock.txt.gz';h=put(d0,H,7120,iter(X));O=dict(shape=H,rank=7120,proof='exact tensor product of Smirnov40 and Perminov178',leaf=d0.name,leaf_sha=h,primary=f.name,primary_sha=hashlib.sha256(f.read_bytes()).hexdigest(),serialized_178=d.name,serialized_178_sha=h0,smirnov40=src);(p/'F117-r7120-exact-stock-certificate.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
