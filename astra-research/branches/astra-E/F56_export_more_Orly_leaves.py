"""Pin and export exact source Orly coefficients for F46 candidate local leaves."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,sys,json
p=Path(__file__).parent;sys.path.insert(0,str(p.parent/'astra-D'))
from audit_D41_public_leaf_export import normal
from audit_D43_materialize_dyadic_6d_witness import save
P={
 '2x20x23-r643':'0a2096a599368681e4fa8390aa90c64e0ed4893cd242000d0ffa95dae0cb1b99',
 '12x20x23-r3126':'3daecd4b6d8761738d79a63795e97e6b0fdc38693e234e2c40804ea5c4db900a',
}
def run():
 for name,want in P.items():
    p0=p/f'F56-Orly-{name}.json';s=hashlib.sha256(p0.read_bytes()).hexdigest();assert s==want;J=json.loads(p0.read_text());q=tuple(J['n']);m=int(name.split('-r')[1]);assert J['m']==m
    V=[]
    for t in range(m):
       v=[];w=F(1)
       for k in 'uvw':
         U=J[k+'_sparse'][str(t)];d,A=normal(zip(U['i'],map(F,U['c']),strict=True));w*=d;v.append(A)
       V.append((w,tuple(v)))
    f=p/('x'.join(map(str,q))+f'_m{m}_Q_F56-Orly-public.txt.gz');h0=save(f,q,m,V);print(q,m,f.name,s,h0,flush=True)
if __name__=='__main__':run()
