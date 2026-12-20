"""Full exact hierarchy replay of the second uniform wide-paired Winograd leaf."""
from pathlib import Path
import json
from replay_B_C_lower_outer_hierarchy import run
from scout_E35_A_C_biaggregate_outer import RULES,support
HERE=Path(__file__).resolve().parent
S=(66,73,55)
def main():
 J=next(q for q in json.loads((HERE/'B-E35-C-REFINED-V3-PALETTE-cap96-budget4-fullmatched.json').read_text())['wins']if tuple(q['shape'])==S);W=J['widths'];G=support(tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in RULES),(2,2,2))
 A=[None,'36x36x37_m20365_Q_odd_LITA_successive_defect_fill.txt.gz','18x30x36_m9880_Q_B-C-lower76-wide113325-kron40x247.txt.gz','36x37x37_m21086_Q_odd_LITA_successive_defect_fill.txt.gz','18x30x37_m10294_Q_B-C-lower76-lambda-E49-unequal.txt.gz','18x36x36_m11200_Q_B-C-lower76-wide113325-strassen11200.txt.gz','30x37x37_m19983_Q_B-C-lower76-wide113325-masked-Winograd19983.txt.gz'];O=[];L=[]
 P=min((*HERE.glob('36x37x37_m20517_*WIDE-PAIRED-d18-W19*-certificate.json'),*HERE.glob('36x37x37_m20513_*gamma-exact-cover*-certificate.json')),key=lambda p:json.loads(p.read_text())['rank']);Q=json.loads(P.read_text());assert Q['verification']['violations']==0
 for i,V in enumerate(G):
    if not i:continue
    K=tuple(min(max(W[a][x]for x,y in V[a]),max(W[a][y]for x,y in V[(a+2)%3]))for a in range(3));r=J['local_prices'][i][1];p=Path(A[i]);Z=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'.verify.log').read_text());assert sorted(Z['shape'])==sorted(K) and Z['rank']==r and Z['violations']==0
    O.append([K,r,[p.name]]);L.append(dict(archive=p.name,**Z))
 R=dict(j=0,leaf=[36,37,37],axis_to_native=[0,1,2],rank=Q['rank'],stem=P.name.removesuffix('-certificate.json'));n=sum(q[1]for q in O)+R['rank'];assert n in (113321,113325)
 D=dict(shape=S,widths=W,outer='Strassen',old=113325 if n<113325 else J['old'],new=n,gain=4 if n<113325 else J['gain'],repairs=[R],other=O,normal_exact_verification=L,ordinary_nested_provenance='B-E35-66x73x55-exact-ordinary.json')
 p=HERE/f'B-E35-WIDE-PAIRED-{n}-EXACT-INVENTORY.json';p.write_text(json.dumps([D],indent=2)+'\n');run(S,p,'wide-paired')
if __name__=='__main__':main()
