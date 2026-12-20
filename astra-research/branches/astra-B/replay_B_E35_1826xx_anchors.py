"""Reassemble the exact 78×85×67 Strassen witness with the best verified changed leaf."""
from pathlib import Path
import json,subprocess
from replay_B_C_lower_outer_hierarchy import run
HERE=Path(__file__).resolve().parent
def main():
 P=json.loads((HERE/'B-E35-PARTIAL-ANCHOR-182652-LEAF-PLAN.json').read_text())
 D=json.loads((HERE/'B-E35-UPPER-ANCHOR-182652-NESTED-LEAVES.json').read_text())
 E=json.loads((HERE/'B-E35-UPPER-ANCHOR-30943-SPLIT.json').read_text())
 exact=[*D['all_checked'],*E['all_checked']];M={Q['rank']:Q['archive']for Q in exact}
 for f in ('42x42x43_m31193_Q_odd_LITA_successive_defect_fill.txt.gz','42x43x43_m32160_Q_odd_LITA_successive_defect_fill.txt.gz'):
    p=HERE/(f.removesuffix('.txt.gz')+'.verify.log')
    if not p.exists():p.write_text(subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',f],text=True))
    t=json.loads(p.read_text());assert t['violations']==0;M[t['rank']]=f;exact.append(dict(archive=f,**t))
 assert all(r in M for i,K,r,o,n,Q in P['plan']if i)
 cand=[f for tag in ('42x43x43_m*partial-anchor18-1-upper*-certificate.json','42x43x43_m*paired-cubic*-paired-B19-prior-chart-certificate.json','42x43x43_m*paired-cubic-wide-B-same-full-C-same-masks-certificate.json','42x43x43_m*C-full-paired-chart*-certificate.json','42x43x43_m*gamma-exact-cover*-certificate.json')for f in HERE.glob(tag)if (f.with_name(f.name.removesuffix('-certificate.json')+'.verify.log').exists() or json.loads(f.read_text()).get('verification',{}).get('violations')==0)]
 assert cand
 f=min(cand,key=lambda p:(json.loads(p.read_text())['rank'],'same-full-C' not in p.name))
 s=f.name.removesuffix('-certificate.json');Q=json.loads(f.read_text());test=Q.get('verification') or json.loads((HERE/(s+'.verify.log')).read_text())
 rank=Q['rank'];assert rank==test['rank']and test['violations']==0
 other=[(K,r,[M[r]])for i,K,r,o,n,j in P['plan']if i]
 total=rank+sum(v[1]for v in other);assert total<=182652;old=182604 if total<182604 else 182643 if total<182643 else 182650 if total<182650 else 182660
 repair=dict(j=0,leaf=[42,43,43],axis_to_native=[0,1,2],rank=rank,stem=s)
 J=dict(shape=[78,85,67],widths=P['base']['widths'],outer='Strassen',old=old,new=total,gain=old-total,old_portfolio=182660,repairs=[repair],other=other,normal_exact_verification=exact)
 p=HERE/f'B-E35-ANCHOR-182K-{total}-EXACT-INVENTORY.json';p.write_text(json.dumps([J],indent=2)+'\n')
 run(tuple(J['shape']),p,'anchor-refined')
if __name__=='__main__':main()
