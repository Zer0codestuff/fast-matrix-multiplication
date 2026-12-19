"""Small independent consistency replay; optional full exact coefficient and lower-certificate replays."""
from pathlib import Path
from subprocess import run
from argparse import ArgumentParser
import hashlib,gzip,json,sys,os
p=Path(__file__).parent
def J(name):return json.loads((p/name).read_text())
def dg(f):
 h=hashlib.sha256()
 with gzip.open(p/f,'rb')as a:
  H=a.readline();h.update(H);N=0
  for line in a:h.update(line);N+=1
 return H.decode().split(),N,h.hexdigest()
def main(k):
 A=J('F158-R45-EXACT-ANY-TWO-C-WIDTHS-OPTIMUM-CERTIFICATE.json');P=J('F135-R45-ALL-FIXTURE-LEAF-ARCHIVES.json')
 names=[(44753,'12x96x82_m44753_Q_F145-multiple-nongauge-transfers','F145-12x96x82-FULL-EXACT.log'),
        (44890,'12x96x82_m44890_Q_F163-r6-shared-half-transfer','F163-12x96x82-r6-shared-half-FULL-EXACT.log'),
        (44981,'12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer','F156-12x96x82-twolevel-control-FULL-EXACT.log'),
        (45069,'12x96x82_m45069_Q_F139-exact-no-transfer','F139-12x96x82-control-FULL-EXACT.log')]
 out=[]
 for rank,n,f in names:
  R=J(n+'-certificate.json');H,rows,d=dg(R['artifact']);assert H==['FMMQ1',*map(str,R['shape']),str(R['rank'])] and rows==R['rank']==rank and d==R['raw_sha']
  S=J(f);assert not S['violations'] and S['rank']==rows and S['equations']==(12*96*82)**2 and S['block_trials']==3
  assert sum(v['active']for v in R['group_instructions'])==rows
  for w in R['group_instructions']:
    f0=next((q for q in P['leaves']if q['leaf']==w['leaf_name']),None)
    if f0 is None:
       shape,n0,key=dg(w['leaf_name']);assert n0==w['leaf_nominal'] and sorted(map(int,shape[1:4]))==sorted(w['leaf_shape']) and key==w['leaf_sha']
    else:
       assert sorted(f0['shape'])==sorted(w['leaf_shape']) and f0['rank']==w['leaf_nominal'] and f0['artifact_sha_uncompressed']==w['leaf_sha']
  out.append(dict(shape=R['shape'],rank=rows,archive_SHA=d,Brent=S['equations'],exact_block_tests=S['block_trials']))
  if k.exact:run([p/'verify_original_128',p/R['artifact']],check=True)
 assert out[3]['rank']-out[0]['rank']==A['fixed_gap']==316
 assert len(A['cases'])==6 and min(t['floor']for t in A['cases'])==A['no_transfer_optimum_any_two_C_widths']==44981
 for u in A['cases']:
   r=u['r'];assert {q['base']for q in u['cases']}=={q for q in range(12)if 7*q<82 and (82-7*q)%r==0};assert all(7*z['base']+r*z['high']==82 for z in u['cases'])
 assert A['no_transfer_optimum_any_two_C_widths']-out[0]['rank']==A['broader_certified_gap']==228
 Ar=J('F169-R45-NESTED-ARITHMETIC-LEDGER.json');Q0={v['rank']:v for v in Ar['results']};assert Q0[44981]['signed_adds']-Q0[44890]['signed_adds']==56538 and Q0[44981]['nonunit_scaling']-Q0[44890]['nonunit_scaling']==19882
 if k.lower:
    commands=[('F122_minimal_r45_singleton_obstructions.py',),('F123_r45_exact_singleton_atlas.py','0','5','4','6','3'),('F124_modular_pencil_price_floor.py','5'),('F133a_modular_grassmann_price_floor.py','5'),('F133b_paired_zero_strata_floor.py','5'),('F133c_exact_paired_pencil_fiber_floor.py','5'),('F137_paired_codim_two_pencils.py','5'),('F138_joint_two_pencil_carriers.py','5'),*[( 'F143_two_level_width_price_floors.py',str(r))for r in (4,5,6)],('F146_fixed_side_width_floors.py','4','44754'),('F147_r45_two_level_final_certificate.py',),('F153a_two_level_width_price_floors.py','4'),('F146_fixed_side_width_floors.py','6','45069'),('F154_exact_r6_pairing_fiber_floor.py','6'),('F155_r6_shared_missing_ray.py',),('F158_finalize_exact_two_level_optimum.py',)]
    for args in commands:run([sys.executable,'-B',*args],cwd=p,check=True,env={**os.environ,'SYMPY_GROUND_TYPES':'flint'})
 print(json.dumps(dict(archives=out,fixed_width_model_gap=316,any_two_C_widths_model_exact_gap=228,shared_half_arithmetic_variant=dict(product_saving=91,signed_add_saving=56538,nonunit_scale_saving=19882),scope=A['scope']),indent=2))
if __name__=='__main__':
 a=ArgumentParser();a.add_argument('--exact',action='store_true');a.add_argument('--lower',action='store_true');main(a.parse_args())
