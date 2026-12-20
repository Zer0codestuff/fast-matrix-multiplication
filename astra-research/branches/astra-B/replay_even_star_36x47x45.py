"""All seven verified leaves and exact 64-entry Strassen routing for 36×47×45."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,hashlib,time
from install_E51_column_aggregate import load,read
from replay_B_C_lower_outer_hierarchy import run

def run_new():
    exp=Path('B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap96-expanded2.json');shape=(36,47,45);J=next(x for x in json.loads(exp.read_text())['results']if x['shape']==list(shape));P=Path('24x24x24_m6401_Q_B-EVEN-LITA-OUTER-Strassen-36x47x45-slot0-certificate.json');Z=json.loads(P.read_text());assert Z['verification']['violations']==0 and Z['rank']==6401
    S=[((12,24,21),3400,'12x21x24_m3400_Q_B-EVEN-STAR-PUBLIC-KRONECKER.txt.gz','12x21x24_m3400_Q_B-EVEN-STAR-PUBLIC-KRONECKER.verify.log'),((24,24,24),6476,'../astra-E/24x24x24_m6476_Q_even_F07S-inner-LITA.txt.gz','../astra-D/audit_E_F12S_leaf_24x24x24_m6476_verify_exact.json'),((12,23,21),3230,'../astra-E/12x21x23_m3230_Q_F46-Orly-public.txt.gz','../astra-E/F46-ALL-LEAVES-EXACT.log'),((24,23,24),6392,'../../../.local/primary/23x24x24_m6392_Q.txt.gz','../astra-D/audit_D64_leaf_23x24x24_m6392_verify_exact.json'),((12,24,24),3800,'12x24x24_m3800_Q_B-EVEN-STAR-PUBLIC-KRONECKER.txt.gz','12x24x24_m3800_Q_B-EVEN-STAR-PUBLIC-KRONECKER.verify.log'),((24,23,21),5990,'21x23x24_m5990_Q_B-EVEN-STAR-BLOCK-SUM.txt.gz','21x23x24_m5990_Q_B-EVEN-STAR-BLOCK-SUM.verify.log')];E=[]
    for K,r,p,proof in S:
        v=[]
        for l in Path(proof).read_text().splitlines():
            if l.startswith('{'):
              t=json.loads(l)
              if t.get('rank',t.get('active'))==r:v.append(t)
        q=v[0];assert sorted(q['shape'])==sorted(K)and not q['violations'];
        with gzip.open(p,'rt')as f:s,a=load(f);assert a==r and sorted(s)==sorted(K)
        E.append(dict(archive=p,verification=proof,**q));
    r=Z['rank']+sum(x[1]for x in S);assert r==J['rank'];A=dict(shape=shape,widths=J['widths'],outer=J['outer'],old=J['old'],new=r,gain=J['old']-r,repairs=[dict(j=0,leaf=Z['shape'],axis_to_native=[0,1,2],rank=Z['rank'],stem=P.name.removesuffix('-certificate.json'))],other=[(s,r,[p])for s,r,p,_ in S],normal_exact_verification=E,old_portfolio=exp.name)
    Q=Path('B-EVEN-36x47x45-STAR-EXACT-INVENTORY.json');Q.write_text(json.dumps([A],indent=2)+'\n');run(shape,Q,'even-shared-stars')
if __name__=='__main__':run_new()
