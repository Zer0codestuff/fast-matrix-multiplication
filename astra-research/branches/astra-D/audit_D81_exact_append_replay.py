"""Independent integer-level direct sum replay for all 5,811 exact leaf rows."""
from pathlib import Path
import gzip,json,hashlib
D=Path(__file__).parent;E=D.parent/'astra-E'
N=D/'D81-leaf5811-provenance.json';J=json.loads(N.read_text());f0=E/'22x22x22_m5130_Q_even_F04-inner-LITA.txt.gz';f1=D/'2x22x22_m681_Q_D81-Orly-public.txt.gz';p=D/'22x22x24_m5811_Q_D81-direct-append.txt.gz'
def parse(s):
   K=list(map(int,s.split()));P=[];j=2
   for k in range(3):
       c=K[j];p=[tuple(K[i:i+2])for i in range(j+1,j+1+2*c,2)];assert c>0 and all(p[x][0]<p[x+1][0]for x in range(c-1));P.append(p);j+=1+2*c
   assert j==len(K);return K[:2],P
h=hashlib.sha256();ns=[]
with gzip.open(p,'rb')as f:
   r=f.readline();h.update(r);assert r==b'FMMQ1 22 22 24 5811\n'
   for w,n in [(22,f0),(2,f1)]:
      with gzip.open(n,'rb')as g:
        z0=hashlib.sha256();s=g.readline();z0.update(s);dims=tuple(map(int,s.split()[1:4]));assert dims==((22,22,22)if w==22 else(2,22,22))
        col_width=(22 if w==22 else 2);off=(0 if w==22 else 22);done=0
        for z in g:
           z0.update(z);v,B=parse(z);s=f.readline();h.update(s);t,W=parse(s);assert v==t
           if w==2:
               B=[B[1],B[2],B[0]]
           A,C,G=B
           assert W[0]==A and W[1]==[(i//col_width*24+i%col_width+off,v)for i,v in C] and W[2]==[(i+22*off,v)for i,v in G]
           done+=1
        ns.append((n.name,done,z0.hexdigest()))
   assert not f.readline()
assert h.hexdigest()==J['sha'] and [n[1]for n in ns]==[5130,681]
R=dict(exact_rows=5811,source_pins=ns,sha256_uncompressed=h.hexdigest(),coverage='disjoint last physical axis 22+2, row-level exact arithmetic, active weights and collared factor positions all verified');(D/'audit_D81_exact_append_replay_result.json').write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
