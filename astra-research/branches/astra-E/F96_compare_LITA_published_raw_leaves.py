"""Exact coefficient-by-coefficient projective replay against the pinned primary LITA archive."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,urllib.request,json,sys
import numpy as np
from F04_materialize_grouped_outer import from_file
from merge_weighted_pairs_exact import normalize
p=Path(__file__).parent

def run(n):
 J=json.loads((p.parents[2]/'.local/ref/renew/lita.tree').read_text());r=(n**3+9*n*n+17*n+12)//3;name=f'{n}x{n}x{n}_r{r}.npz';q=f'schemes/{name}';w=next(z for z in J['tree']if z['path']==q);q=f'https://raw.githubusercontent.com/khoruzhii/lita/{J["sha"]}/{q}';f=p/('F96-published-'+name)
 b=urllib.request.urlopen(q,timeout=60).read() if not f.exists() else f.read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==w['sha'];f.write_bytes(b);S=np.load(f);D=json.loads(str(S['metadata_json']));assert D['rank']==r and D['tensor']==[n]*3
 print('downloaded',q,hashlib.sha256(b).hexdigest(),len(b),flush=True)
 path=f'{n}x{n}x{n}_m{r}_Q_F88-even-stock.txt.gz';h,T=from_file(p/path,(n,)*3);assert len(T)==r
 maps={k:[S[k+'_'+s]for s in ('indptr','indices','numerators','denominators')]for k in 'uvw'};z=0
 for j,(w0,V) in enumerate(T):
    g=F(1);V0=[]
    for i,k in enumerate('uvw'):
       P,I,N,D=maps[k];Y={};
       for t in range(int(P[j]),int(P[j+1])):
          a=int(I[t]);a=a%n*n+a//n if k=='w' else a;Y[a]=F(int(N[t]),int(D[t]));z+=1
       a,U=normalize(Y);g*=a;V0.append(tuple(U))
    assert g==w0 and tuple(V0)==V,(j,g,w0)
 R=dict(leaf=path,source=q,primary_archive_sha=hashlib.sha256(b).hexdigest(),all_terms=r,all_factor_nonzeros=z,mismatches=0)
 (p/f'F96-LITA-{n}-PUBLIC-ARCHIVE-ALL-COEFFICIENTS-EXACT.json').write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
