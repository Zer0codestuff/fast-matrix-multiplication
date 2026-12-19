"""Matched and fully replayed 64×69×53 lambda-only Winograd upper bound."""
from pathlib import Path
import json
from replay_B_C_lower_outer_hierarchy import run
from scout_E35_A_C_biaggregate_outer import support,winograd_certificate
HERE=Path(__file__).resolve().parent
S=(64,69,53)
def main():
 J=next(q for q in json.loads((HERE/'B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json').read_text())['wins']if tuple(q['shape'])==S);W=J['widths'];
 T=winograd_certificate()['outer_signs'];G=support(tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T),(2,2,2))
 A=['34x35x35_m18056_Q_odd_LITA_successive_defect_fill.txt.gz','34x34x35_m17409_Q_odd_LITA_successive_defect_fill.txt.gz','18x34x34_m10562_Q_B-C-lower76-anchor-public-E49.txt.gz','30x34x35_m16954_Q_E38_B_E_combined.txt.gz','18x30x35_m9764_Q_B-C-lower76-lambda-E49-unequal.txt.gz',None,'18x30x35_m9764_Q_B-C-lower76-lambda-E49-unequal.txt.gz']
 O=[];L=[];P=next(HERE.glob('34x35x35_m17896_*q17-w4*-certificate.json'));Q=json.loads(P.read_text());assert Q['verification']['violations']==0
 for i,V in enumerate(G):
    if i==5:continue
    K=tuple(min(max(W[a][x]for x,y in V[a]),max(W[a][y]for x,y in V[(a+2)%3]))for a in range(3));r=J['local_prices'][i][1];p=Path(A[i]);Z=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'.verify.log').read_text());assert sorted(Z['shape'])==sorted(K) and Z['rank']==r and Z['violations']==0
    O.append([K,r,[p.name]]);L.append(dict(archive=p.name,**Z))
 Repair=dict(j=5,leaf=[34,35,35],axis_to_native=[0,1,2],rank=17896,stem=P.name.removesuffix('-certificate.json'));n=sum(q[1]for q in O)+Repair['rank'];assert n==J['new']==100405
 D=dict(shape=S,widths=W,outer='Winograd',old=J['old'],new=n,gain=J['gain'],repairs=[Repair],other=O,normal_exact_verification=L)
 p=HERE/'B-E35-LAMBDA-ONLY-100405-EXACT-INVENTORY.json';p.write_text(json.dumps([D],indent=2)+'\n');run(S,p,'lambda-only')
if __name__=='__main__':main()
