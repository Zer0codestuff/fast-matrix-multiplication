"""Consolidate exact two C widths optimum using stronger public small-tensor lower and a physical control."""
from pathlib import Path
import json
p=Path(__file__).parent
def run():
  A=json.loads((p/'F147-R45-ALL-TWO-LEVEL-C-WIDTH-CERTIFICATE.json').read_text())
  F=json.loads((p/'F153a-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r4.json').read_text())
  G=json.loads((p/'F155-R45-R6-SHARED-MISSING-RAY-CERTIFICATE.json').read_text())
  for z in A['cases']:
    if z['r']==4:
       for W in z['cases']:
          X=next(k for k in F['fixtures'] if k['base']==W['base'] and k['high']==W['high'])
          W.update(floor=X['floor'],proof='F153a-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r4.json',rank_lower_public='https://github.com/Justus42/matmul-rank-n2m/tree/53e9608398bbeaaa7b9306d5b732f23ff6997171')
       z['floor']=min(W['floor']for W in z['cases'])
    if z['r']==6:
       X=next(k for k in z['cases'] if (k['base'],k['high'])==(10,2))
       assert X['floor']==G['best']['cost']==44981
       X['attainer']='12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer-certificate.json'
       X['attainer_proof']='F155-R45-R6-SHARED-MISSING-RAY-CERTIFICATE.json'
  opt=min(z['floor']for z in A['cases']);assert opt==44981
  B=json.loads((p/'12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer-certificate.json').read_text());assert B['rank']==opt
  V=json.loads((p/'F156-12x96x82-twolevel-control-FULL-EXACT.log').read_text());assert V['rank']==opt and not V['violations']
  A.update(no_transfer_floor_any_two_C_widths=opt,no_transfer_optimum_any_two_C_widths=opt,broader_certified_gap=opt-A['physical_after'],no_transfer_physical_attainer_any_two_widths=dict(archive=B['artifact'],archive_sha=B['raw_sha'],certificate='12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer-certificate.json',full_exact=V),proof_update='Jeserigk paper/Lean check ranks <4,2,4>=26 over every field, Palomar 000064; fixed-width r=6 direct rational attainer in F155/F156 ties already proved lower bound.')
  (p/'F158-R45-EXACT-ANY-TWO-C-WIDTHS-OPTIMUM-CERTIFICATE.json').write_text(json.dumps(A,indent=2)+chr(10));print({k:v if k!='cases'else [(u['r'],u['floor'])for u in v]for k,v in A.items()})
  p1=p/'12x96x82_m44753_Q_F145-multiple-nongauge-transfers-certificate.json';M=json.loads(p1.read_text());M['two_widths_uniform_AB_catalogue_floor']=opt;M['two_widths_uniform_AB_catalogue_optimum']=opt;M['two_width_certificate']='F158-R45-EXACT-ANY-TWO-C-WIDTHS-OPTIMUM-CERTIFICATE.json';M['broader_certified_gap']=A['broader_certified_gap'];M['no_transfer_control_any_two_widths']=A['no_transfer_physical_attainer_any_two_widths']['certificate'];p1.write_text(json.dumps(M,indent=2)+chr(10))
if __name__=='__main__':run()
