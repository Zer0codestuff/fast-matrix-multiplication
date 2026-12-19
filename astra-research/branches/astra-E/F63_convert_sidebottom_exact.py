"""Convert pinned Sidebottom oblique source factors, checking official decompressed factor hashes."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import gzip,hashlib,sys,json,time
p=Path(__file__).parent;sys.path.insert(0,str(p.parent/'astra-D'))
from audit_D41_public_leaf_export import normal
from audit_D43_materialize_dyadic_6d_witness import save
Q={(20,22,23): (5235,'84b804aca5ed519e977abfeffc28fcff29d88bb2d0607e7829060747d43dd5c9'),(21,22,23):(5316,'a2723dc8e78caf126910b778f8e08cbd5c147b2caff136c1ddc6473cb9d285b3')}

def run():
 O=[]
 for q,(m,s) in Q.items():
    n='x'.join(map(str,q));path=p/f'F63-Sidebottom-{n}-r{m}.json.gz';raw=gzip.decompress(path.read_bytes());T=json.loads(raw);assert tuple(T['n'])==q and T['m']==m and T['z2'] is False
    assert hashlib.sha256(raw[raw.index(b'"u":['):]).hexdigest()==s
    def terms():
       for J in zip(*(T['uvw'[i]]for i in range(3)),strict=True):
          C=[normal([(z['index'],F(str(z['value'])))for z in R])for R in J];yield prod(w for w,_ in C),tuple(R for _,R in C)
    f=p/f'{n}_m{m}_Q_F63-Sidebottom-public.txt.gz';h=save(f,q,m,terms());z=dict(shape=q,rank=m,primary='gsidebottom/mat_mul@a39a5b6cb900de9a6f461277a1b99b5418b37bcd',published_factor_hash=s,source=path.name,artifact=f.name,sha256_uncompressed=h);O.append(z);print(z,flush=True)
 (p/'F63-SIDEBOTTOM-PUBLIC-LEAF-PROVENANCE.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
