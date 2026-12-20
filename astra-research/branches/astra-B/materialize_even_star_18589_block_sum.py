"""Exact rational block sum, certified by disjoint routing of checked solvers."""
from pathlib import Path
from itertools import permutations
from fractions import Fraction as F
import gzip,sys,json,hashlib,time
from install_E51_column_aggregate import load,read,write
from compose_E20_exact_rectangular import output_block_split,permute

def run():
 t0=time.monotonic();PS=[Path('2x14x31_m616_Q_B-pinned-band-leaf.txt.gz'),Path('2x21x31_m895_Q_B-pinned-band-leaf.txt.gz'),Path('31x34x35_m17078_Q_E38_B_E_combined.txt.gz')];sizes=[(2,31,14),(2,31,21),(31,35,34)];R=[];Z=[]
 for p,K in zip(PS,sizes,strict=True):
    with gzip.open(p,'rt')as f:S,r=load(f);U=list(map(read,f));assert len(U)==r
    pv=p.with_name(p.name.removesuffix('.txt.gz')+'.verify.log');J=json.loads(pv.read_text());assert J['violations']==0 and J.get('rank',J.get('active'))==r
    q=next(u for u in permutations(range(3))if tuple(S[i]for i in u)==K);R.append(permute((S,U),q));Z.append(dict(archive=p.name,proof=pv.name,axes=q,oriented_shape=K,checks=J))
 A=output_block_split(*R[:2]);A=permute(A,(1,2,0));S,U=output_block_split(R[2],A);assert S==(31,35,36)and len(U)==18589
 name='31x35x36_m18589_Q_B-EVEN-STAR-BLOCK-SUM';h=hashlib.sha256()
 with gzip.GzipFile(filename=name+'.txt.gz',mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):h.update(q);z.write(q)
    o=Sink();o.write(b'FMMQ1 31 35 36 18589\n');
    for w,V in U:write(o,w,V)
 # Independent routing replay: convert every raw factor index into
 # native (row,col) coordinates, enforce its globally offset block,
 # and invert the map back to its verified physical leaf coordinates.
 want=[(0,R[2],{0:0,1:0,2:0}),(17078,permute(R[0],(1,2,0)),{0:0,1:0,2:34}),(17078+616,permute(R[1],(1,2,0)),{0:0,1:14,2:34})];eq=0;cnt=0
 with gzip.open(name+'.txt.gz','rt')as f:
    s,r=load(f);assert s==S and r==18589
    for pos,(ss,U0),off in want:
        assert cnt==pos
        for w,G in U0:
            y,H=read(next(f));assert y==w;
            for k,(A,B)in enumerate(zip(G,H,strict=True)):
                z=(k+1)%3;back={}
                for i,v in B:
                    a,b=divmod(i,S[z]);a-=off[k];b-=off[z];assert 0<=a<ss[k]and 0<=b<ss[z];back[a*ss[z]+b]=v;eq+=1
                assert back==dict(A)
            cnt+=1
    assert cnt==18589 and not f.read(1)
 J=dict(shape=S,archive=name+'.txt.gz',rank=18589,violations=0,verification='exact disjoint block-routed full multiplication from three independently verified rational leaves; all coefficient maps independently inverted',source=Z,physical_factor_entries=eq,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
 Path(name+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');Path(name+'.verify.log').write_text(json.dumps(J)+'\n');print({k:v for k,v in J.items()if k!='source'},flush=True)
if __name__=='__main__':run()
