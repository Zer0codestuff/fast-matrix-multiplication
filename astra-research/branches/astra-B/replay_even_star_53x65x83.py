"""Exact 29-stencil hierarchy for four reused, independently verified even-star leaves."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json
from install_E51_column_aggregate import load
from replay_B_C_lower_outer_hierarchy import run
from scout_E35_one_defect_outer_frontier import ROOT,read,check,support,local,leaves


def run_new():
 exp=Path('B-EVEN-LITA-SHARED-STAR-MASK-FAST-cap96-outer5-sourcesALL.json');shape=(53,65,83);J=next(x for x in json.loads(exp.read_text())['results']if x['shape']==list(shape));P=next(Path('.').glob('22x22x22_m5006_Q_B-EVEN-LITA-OUTER-*-53x65x83-slot2-certificate.json'));Z=json.loads(P.read_text());assert Z['verification']['violations']==0 and Z['rank']==5006
 f=J['outer'];D=next(x for x in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if x['file']==f);W=J['widths'];Q=tuple(map(len,W));T=tuple(tuple(tuple(F(str(v))for v in V)for V in W0)for W0 in read(Q,D));check(T,Q);L=leaves();A=support(T,Q)
 P0={5130:'22x22x22_m5130_Q_B-EVEN-STAR-stock-adapted.txt.gz',2388:'9x21x22_m2388_Q_B-pinned-band-leaf.txt.gz',4674:'17x22x22_m4674_Q_B-pinned-band-leaf.txt.gz',5053:'../../../.local/primary/21x22x22_m5053_Q.txt.gz',2541:'9x22x22_m2541_Q_B-pinned-band-leaf.txt.gz',1989:'9x17x22_m1989_Q_B-EVEN-STAR-CATALOG53-BLOCK-SUM.txt.gz',1879:'9x17x21_m1879_Q_B-pinned-band-leaf.txt.gz'}
 O={};S=[];E=[];rep={i for i,_ in J['repairs']};assert rep=={2,3,4,5}
 for i,V in enumerate(A):
    if i in rep:continue
    K=tuple(min(max(W[j][a]for a,b in V[j]),max(W[j][b]for a,b in V[j-1]))for j in range(3));_,r,_=local(L,V,W);p=P0[r];name=Path(p).name.removesuffix('.txt.gz')+'.verify.log';q=json.loads(Path(name).read_text());assert q.get('rank',q.get('active'))==r and sorted(q['shape'])==sorted(K) and q['violations']==0,(p,q)
    with gzip.open(p,'rt')as fh:s,a=load(fh);assert a==r and sorted(s)==sorted(K)
    if p not in O:E.append(dict(verification_file=name,**q));O[p]=True
    S.append((K,r,[p]))
 r=Z['rank']*len(rep)+sum(x[1]for x in S);assert r==124117;A0=dict(shape=shape,widths=W,outer=f,outer_axes=Q,outer_coefficients=[[[str(v)for v in V]for V in U]for U in T],old=J['old'],new=r,gain=J['old']-r,repairs=[dict(j=i,leaf=Z['shape'],axis_to_native=[0,1,2],rank=Z['rank'],stem=P.name.removesuffix('-certificate.json'))for i in sorted(rep)],other=S,normal_exact_verification=E,old_portfolio=exp.name)
 Q0=Path('B-EVEN-53x65x83-STAR-EXACT-INVENTORY.json');Q0.write_text(json.dumps([A0],indent=2)+'\n');run(shape,Q0,'even-shared-stars-catalog29')
if __name__=='__main__':run_new()
