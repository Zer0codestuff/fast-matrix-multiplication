"""Pinned direct sum for exact Q leaf <22,23,24> at 5413+707 products."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,sys,json
from math import prod
p=Path(__file__).parent;sys.path.insert(0,str(p.parent/'astra-D'))
from audit_D41_public_leaf_export import normal
from audit_D43_materialize_dyadic_6d_witness import orient,save
from verify_tensor import read as brentread
ROOT=p.parents[2]
def run():
 p0=p/'F34-public-Orly-2x22x23-r707.json';s=hashlib.sha256(p0.read_bytes()).hexdigest();assert s=='e5b5f75a96b8f5b573f6059753742fc0eb41404eeb805d8172f6078d80e94647';J=json.loads(p0.read_text());q=tuple(J['n']);assert q==(2,22,23) and J['m']==707
 V=[]
 for t in range(J['m']):
   x=[];w=F(1)
   for k in 'uvw':
     U=J[k+'_sparse'][str(t)];d,A=normal(zip(U['i'],map(F,U['c']),strict=True));w*=d;x.append(A)
   V.append((w,tuple(x)))
 f=p/'2x22x23_m707_Q_F34-Orly-public.txt.gz';h0=save(f,q,707,V)
 B=orient((q,V),(22,23,2));p1=ROOT/'.local/odd2/22x22x23_m5413_Q.txt.gz';d,T,rr,l,s1=brentread(p1);assert rr=='Q' and l=='trace' and len(T)==5413
 A=orient((d,[(w,(X,Y,Z))for w,X,Y,Z in T]),(22,23,22));O=(22,23,24);R=[]
 for off,(D,X)in ((0,A),(22,B)):
   for w,(U,V,W) in X:
      R.append((w,(U,tuple(((i//D[2])*O[2]+i%D[2]+off,v)for i,v in V),tuple((i+off*O[0],v)for i,v in W))))
 f=p/'22x23x24_m6120_Q_F34-direct-append.txt.gz';hh=save(f,O,len(R),R);assert len(R)==6120
 J=dict(shape=O,rank=6120,name=f.name,sha256=hh,children=[dict(file=str(p1.relative_to(ROOT)),sha256=s1,oriented=[22,23,22],rank=5413),dict(file='2x22x23_m707_Q_F34-Orly-public.txt.gz',source=p0.name,published_archive_sha256=s,physical_sha256=h0,orientation=[22,23,2],rank=707)])
 (p/'F34-LEAF-6120-PROVENANCE.json').write_text(json.dumps(J,indent=2)+'\n');print(J)
if __name__=='__main__':run()
