"""Exact seven-leaf Strassen hierarchy, new boundary/lower allocation."""
from pathlib import Path
import gzip,json,hashlib,time
from install_E51_column_aggregate import load
from replay_B_C_lower_outer_hierarchy import run

def run_new():
 exp=Path('B-EVEN-LITA-SHARED-STAR-MASK-OUTER-cap96-expanded2.json');shape=(54,71,67);J=next(x for x in json.loads(exp.read_text())['results']if x['shape']==list(shape));P=Path('36x36x36_m19460_Q_B-EVEN-LITA-OUTER-Strassen-54x71x67-slot0-certificate.json');Z=json.loads(P.read_text());assert Z['verification']['violations']==0 and Z['rank']==19460
 S=[((18,36,31),10216,'18x31x36_m10216_Q_B-C-lower76-even-star-next-E49.txt.gz'),((36,36,36),19648,'36x36x36_m19648_Q_B-EVEN-STAR-stock-adapted.txt.gz'),((18,35,31),10108,'18x31x35_m10108_Q_B-C-lower76-even-star-next-E49.txt.gz'),((36,35,36),19522,'35x36x36_m19522_Q_B-EVEN-STAR-PRIMARY-ONE-CUT.txt.gz'),((18,36,36),11200,'18x36x36_m11200_Q_B-C-lower76-wide113325-strassen11200.txt.gz'),((36,35,31),18589,'31x35x36_m18589_Q_B-EVEN-STAR-BLOCK-SUM.txt.gz')];E=[]
 for K,r,p in S:
    proof=p.removesuffix('.txt.gz')+'.verify.log';q=json.loads(Path(proof).read_text());assert q.get('rank',q.get('active'))==r and sorted(q['shape'])==sorted(K) and q['violations']==0,(p,q)
    with gzip.open(p,'rt')as f:s,a=load(f);assert a==r and sorted(s)==sorted(K)
    E.append(dict(verification_file=proof,**q));
 r=Z['rank']+sum(x[1]for x in S);assert r==108743;A=dict(shape=shape,widths=J['widths'],outer=J['outer'],old=J['old'],new=r,gain=J['old']-r,repairs=[dict(j=0,leaf=Z['shape'],axis_to_native=[0,1,2],rank=Z['rank'],stem=P.name.removesuffix('-certificate.json'))],other=[(s,r,[p])for s,r,p in S],normal_exact_verification=E,old_portfolio=exp.name)
 Q=Path('B-EVEN-54x71x67-STAR-EXACT-INVENTORY.json');Q.write_text(json.dumps([A],indent=2)+'\n');run(shape,Q,'even-shared-stars-tradeoff')
if __name__=='__main__':run_new()
