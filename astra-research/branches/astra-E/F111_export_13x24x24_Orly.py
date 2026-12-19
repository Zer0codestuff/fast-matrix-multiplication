from pathlib import Path
from fractions import Fraction as F
import json,urllib.request,hashlib
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from five_cut_transport import ROOT
p=Path(__file__).parent
J=json.loads((ROOT/'.local/ref/renew/avivorly.tree').read_text());q='r16/13x24x24-r4214.json';r=next(x for x in J['tree']if x['path']==q);url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{J["sha"]}/{q}';f=p/'F111-public-Orly-13x24x24-r4214.json';b=urllib.request.urlopen(url).read() if not f.exists()else f.read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==r['sha'];f.write_bytes(b);S=json.loads(b);n=S['m'];u=tuple(S['n']);assert n==4214 and u==(13,24,24);R=[]
for i in range(n):
   V=[]
   for k in 'uvw':
      T=S[k+'_sparse'][str(i)];V.append({j:F(z)for j,z in zip(T['i'],T['c'],strict=True)})
   R.append((F(1),tuple(V)))
q,G=pack(u,R);dest=p/'13x24x24_m4214_Q_F111-Orly-pinned.txt.gz';h=put(dest,q,n,iter(G));L=dict(leaf=dest.name,primary=url,git_blob=r['sha'],primary_sha=hashlib.sha256(b).hexdigest(),artifact_sha_uncompressed=h,rank=n);(p/'F111-Orly-13x24x24-r4214-provenance.json').write_text(json.dumps(L,indent=2)+'\n');print(L,flush=True)
