"""Pin and export exact source Orly coefficients for F46 candidate local leaves."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,sys,json
p=Path(__file__).parent;sys.path.insert(0,str(p.parent/'astra-D'))
from audit_D41_public_leaf_export import normal
from audit_D43_materialize_dyadic_6d_witness import save
P={
 '2x22x25-r772':'61285fdf5f364c5f65169327b83ad909867f1c2eec1c7d47a9757a5688690138',
 '13x22x25-r4140':'a0b26c880c781bbeb997377f3f3847737b810eed6418b864f027b2612f39a6e0',
 '2x24x25-r844':'068935ad55e0e77c73fdc8c5fd900a46e752e0a39e7189cc5edf92b6aedbbda2',
 '13x24x25-r4406':'3064b158d396dde622ae32f4f866f255a57a31f6abd24cbdb7bc56a6b5c1d13d',
}
def run():
 for name,want in P.items():
    p0=p/f'F70-Orly-{name}.json';s=hashlib.sha256(p0.read_bytes()).hexdigest();assert s==want;J=json.loads(p0.read_text());q=tuple(J['n']);m=int(name.split('-r')[1]);assert J['m']==m
    V=[]
    for t in range(m):
       v=[];w=F(1)
       for k in 'uvw':
         U=J[k+'_sparse'][str(t)];d,A=normal(zip(U['i'],map(F,U['c']),strict=True));w*=d;v.append(A)
       V.append((w,tuple(v)))
    f=p/('x'.join(map(str,q))+f'_m{m}_Q_F70-Orly-public.txt.gz');h0=save(f,q,m,V);print(q,m,f.name,s,h0,flush=True)
if __name__=='__main__':run()
