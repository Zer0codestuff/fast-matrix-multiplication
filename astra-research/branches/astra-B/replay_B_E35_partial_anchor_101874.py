"""Route exact leaf archives for the d17 partial anchor Winograd improvement."""
import json,subprocess
from pathlib import Path
from replay_B_C_lower_outer_hierarchy import run
HERE=Path(__file__).resolve().parent

def main():
 P=json.loads((HERE/'B-E35-PARTIAL-ANCHOR-101877-LEAF-PLAN.json').read_text())
 q=HERE/'B-E35-PARTIAL-ANCHOR-101877-NESTED-LEAVES.json'
 if not q.exists():q=HERE/'B-E35-PARTIAL-ANCHOR-101877-NESTED-STRUCTURAL-PROOFS.json'
 Q=json.loads(q.read_text())
 all_exact=list(Q['exact']);R={}
 if Q.get('structurally_verified'):all_exact.extend(Q['nested'])
 for J in Q['nested']:R[J['rank']]=J['archive']
 for s in ('34x35x35_m18056_Q_odd_LITA_successive_defect_fill.txt.gz','34x34x35_m17409_Q_odd_LITA_successive_defect_fill.txt.gz','32x34x35_m17194_Q_E38_B_E_combined.txt.gz'):
    out=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',s],text=True);K=json.loads(out);assert K['violations']==0
    p=Path(s).name.removesuffix('.txt.gz');(HERE/(p+'.verify.log')).write_text(out);all_exact.append(dict(archive=s,**K));R[K['rank']]=s;print('verified',s,K['equations'],flush=True)
 f=next(HERE.glob('34x35x35_m17989_Q_B-E35-one-defect-*-column-aggregates-certificate.json'))
 Q0=json.loads(f.read_text());C=tuple(Q0['shape']);N=Q0['rank'];assert N==17989 and C==(34,35,35)
 f0=f.name.removesuffix('-certificate.json');T=json.loads((HERE/(f0+'.verify.log')).read_text());assert T['rank']==N and T['violations']==0
 repairs=[dict(j=5,leaf=C,axis_to_native=(0,1,2),rank=N,stem=f0)];other=[];sum0=0
 for i,K,r,o,n,j in P['plan']:
    if i==5:assert tuple(K)==C;continue
    assert r==o==n
    other.append((K,r,[R[r]]));sum0+=r
 assert sum0+N==101874
 W=dict(shape=(66,69,53),widths=P['base']['widths'],outer='Winograd',old=101876,new=sum0+N,gain=2,old_portfolio=101878,repairs=repairs,other=other,normal_exact_verification=all_exact)
 inv=HERE/'B-E35-PARTIAL-ANCHOR-101874-EXACT-INVENTORY.json';inv.write_text(json.dumps([W],indent=2)+'\n')
 run(tuple(W['shape']),inv,'partial-anchor')
if __name__=='__main__':main()
