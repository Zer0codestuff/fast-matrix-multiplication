"""Pin and export exact source Orly coefficients for F46 candidate local leaves."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,sys,json
p=Path(__file__).parent;sys.path.insert(0,str(p.parent/'astra-D'))
from audit_D41_public_leaf_export import normal
from audit_D43_materialize_dyadic_6d_witness import save
P={
 '2x21x23-r674':'032f7199322d29ef8060bb5928152c385a31c014ba3c69b7484b4b83e1c90076',
 '12x21x23-r3230':'e0aa6852de651a12f0b25ef591216528c6f046b4ee00b16cd9e81888237a3766',
 '12x22x23-r3414':'a26d75b5c9e9686301917ea4cbf7328bbac1445b15c0c97c26f4c98d6d448351',
}
def run():
 for name,want in P.items():
    p0=p/f'F46-Orly-{name}.json';s=hashlib.sha256(p0.read_bytes()).hexdigest();assert s==want;J=json.loads(p0.read_text());q=tuple(J['n']);m=int(name.split('-r')[1]);assert J['m']==m
    V=[]
    for t in range(m):
       v=[];w=F(1)
       for k in 'uvw':
         U=J[k+'_sparse'][str(t)];d,A=normal(zip(U['i'],map(F,U['c']),strict=True));w*=d;v.append(A)
       V.append((w,tuple(v)))
    f=p/('x'.join(map(str,q))+f'_m{m}_Q_F46-Orly-public.txt.gz');h0=save(f,q,m,V);print(q,m,f.name,s,h0,flush=True)
if __name__=='__main__':run()
