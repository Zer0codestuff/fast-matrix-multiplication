"""Integrate the verified λ-only leaf and exact ordinary public leaves."""
from pathlib import Path
import hashlib,sys,gzip,json,subprocess
from fractions import Fraction as F
from math import prod
from itertools import product
from replay_B_C_lower_outer_hierarchy import run
from scout_E35_A_C_biaggregate_outer import support,winograd_certificate
from export_B_public_band_leaves import normalized
HERE=Path(__file__).resolve().parent
BLOB='4d95f836ec30f5442478a46989c8c61f48441663';FACTORS='05c2601919448fafc2507c43ae43ac3986dd30c1db32fd5f95ca08c8b2cdb1eb'
SIDE='30x28x31_m12142_Q_B-Sidebottom-oblique-pinned.txt.gz'

def convert():
 p=HERE/'28x30x31_m12142_Q-GSidebottom-public-source.json.gz';b=p.read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==BLOB
 u=gzip.decompress(b);assert hashlib.sha256(u[u.index(b'"u":['):]).hexdigest()==FACTORS
 J=json.loads(u);S=tuple(J['n']);n=J['m'];assert S==(30,28,31) and n==12142 and not J['z2'];h=hashlib.sha256();r=0
 with gzip.GzipFile(filename=SIDE,mode='wb',mtime=0,compresslevel=3)as z:
    def put(s):q=s.encode();h.update(q);z.write(q)
    put(f'FMMQ1 30 28 31 {n}\n')
    for X in zip(*(J[k]for k in 'uvw'),strict=True):
        Q=tuple(normalized((x['index'],x['value'])for x in U)for U in X);w=prod(f for f,_ in Q);assert w
        F0=[w.numerator,w.denominator]
        for f,R in Q:F0.extend([len(R),*(v for a in R for v in a)])
        put(' '.join(map(str,F0))+'\n');r+=1
 assert r==n
 return dict(source=p.name,published_git_blob_sha1=BLOB,published_payload_sha256=FACTORS,compressed_sha256=hashlib.sha256(b).hexdigest(),archive=SIDE,sha256_uncompressed=h.hexdigest())

def main():
 S=(58,61,33);D=next(x for x in json.loads((HERE/'B-E35-C-REFINED-V2-PALETTE-cap96-budget4.json').read_text())['wins']if tuple(x['shape'])==S);assert D['outer']=='Winograd'and D['new']==53828
 F0=convert();check=SIDE.removesuffix('.txt.gz')+'.verify.log';q=Path(check)
 if not q.exists():q.write_text(subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',SIDE],text=True))
 T=json.loads(q.read_text());assert T['rank']==12142 and T['violations']==0;F0['verification']=T
 A=['30x31x31_m12892_Q_odd_LITA_successive_defect_fill.txt.gz','30x30x31_m12381_Q_odd_LITA_successive_defect_fill.txt.gz','2x30x30_m1253_Q_B-pinned-band-leaf.txt.gz',SIDE,'2x28x31_m1194_Q_B-pinned-band-leaf.txt.gz',None,'2x28x31_m1194_Q_B-pinned-band-leaf.txt.gz'];L=[]
 P0=next(HERE.glob('30x31x31_m12772_*full-paired-chart*-certificate.json'));J0=json.loads(P0.read_text());assert J0['verification']['violations']==0
 repair=[dict(j=5,leaf=[30,31,31],axis_to_native=[0,1,2],rank=12772,stem=P0.name.removesuffix('-certificate.json'))]
 W=D['widths'];s=winograd_certificate()['outer_signs'];G=support(tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in s),(2,2,2));O=[]
 for i,V in enumerate(G):
    if i==5:continue
    K=tuple(min(max(W[a][x]for x,y in V[a]),max(W[a][y]for x,y in V[(a+2)%3]))for a in range(3));r=D['local_prices'][i][1];p=Path(A[i]);v0=p.with_name(p.name.removesuffix('.txt.gz')+'.verify.log');v1=p.with_name(p.name.removesuffix('.txt.gz')+'.crt-verify.json');z=json.loads((v0 if v0.exists()else v1).read_text());assert sorted(z['shape'])==sorted(K) and z['rank']==r and z['violations']==0
    O.append([K,r,[p.name]]);L.append(dict(archive=p.name,**z))
 assert sum(v[1] for v in O)+repair[0]['rank']==D['new'];I=dict(shape=S,widths=W,outer='Winograd',old=D['old'],new=D['new'],gain=D['gain'],repairs=repair,other=O,normal_exact_verification=L,sidebottom_provenance=F0)
 p=HERE/'B-E35-LAMBDA-ONLY-53828-EXACT-INVENTORY.json';p.write_text(json.dumps([I],indent=2)+'\n');run(S,p,'lambda-only')
if __name__=='__main__':main()
