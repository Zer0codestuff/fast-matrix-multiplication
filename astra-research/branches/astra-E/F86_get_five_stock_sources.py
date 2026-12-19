import json,urllib.request,hashlib
from pathlib import Path
repo=Path('../../../.local/ref/renew')
for src,base,paths in [('avivorly','avivorly/matmul-explicit-schemes',['r17/15x15x19-r2482.json','r17/15x18x19-r2918.json']),('lita','khoruzhii/lita',['schemes/18x18x18_r3022.npz'])]:
 J=json.loads((repo/(src+'.tree')).read_text());store=[]
 for name in paths:
    Z=next(z for z in J['tree'] if z['path']==name);url=f'https://raw.githubusercontent.com/{base}/{J["sha"]}/{name}';p=Path('F86-public-'+Path(name).name);b=urllib.request.urlopen(url).read() if not p.exists() else p.read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==Z['sha'];p.write_bytes(b);store.append(dict(name=p.name,sha=hashlib.sha256(b).hexdigest(),primary=url,git_blob=Z['sha']))
 print(store,flush=True)
