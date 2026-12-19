"""Consolidate exact two-width no-transfer price floors and the fully verified transfer witness."""
from pathlib import Path
import json
from F107_no_transfer_p7_r25_complete_AB import table
p=Path(__file__).parent
P=table();Yang=(0,8,14,20,25,31,37,43)
def price(w):
  assert w>=0
  return P[tuple(sorted((6,24,w)))]if 0<w<=96 else int(w>96)*10**12
def floor(r,q,h):
  m0=[1]*27+[3]*6;D={0:0}
  for m in m0:
    V={}
    for s,k in D.items():
      for t in range(m+1):
         w=m*q+h*t
         if w>96:continue
         V[s+t]=min(V.get(s+t,10**18),k+price(w))
    D=V
  return min((v for a,v in D.items()if a>=Yang[r]),default=10**18)
def groups(r):
 return [(q,(82-7*q)//r)for q in range(12)if 7*q<82 and (82-7*q)%r==0]
def run():
  A=[]
  for r in range(1,4):
    Z=[dict(base=q,high=h,floor=floor(r,q,h))for q,h in groups(r)]
    A.append(dict(r=r,proof='exact aggregate bounded knapsack using Yang high tensor rank lower',cases=Z))
  for r,f in [(4,'F146-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r4.json'),(5,'F143-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r5.json'),(6,'F143-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r6.json')]:
    J=json.loads((p/f).read_text());Z=[]
    assert {(d['base'],d['high'])for d in J['fixtures']}==set(groups(r))
    for W in J['fixtures']:
       h0=dict(base=W['base'],high=W['high'],floor=W['floor'],proof=f)
       if (r,W['base'],W['high'])==(5,11,1):
          K='F138-R45-JOINT-TWO-PENCIL-PRICE-FLOOR-r5.json';V=json.loads((p/K).read_text())['fixtures'][0];h0.update(floor=V['floor'],proof=K,attainer='12x96x82_m45069_Q_F139-exact-no-transfer-certificate.json')
       Z.append(h0)
    A.append(dict(r=r,cases=Z))
  for q in A:q['floor']=min(z['floor']for z in q['cases'])
  floor0=min(z['floor']for z in A);assert floor0==44818
  J='12x96x82_m44753_Q_F145-multiple-nongauge-transfers-certificate.json'
  V=json.loads((p/J).read_text());K=json.loads((p/'F145-12x96x82-FULL-EXACT.log').read_text());assert V['rank']==K['rank']==44753 and not K['violations']
  O=dict(shape=[12,96,82],base_widths=[6,24],outer_source=V['source'],no_transfer_floor_any_two_C_widths=44818,no_transfer_optimum_pinned_C_widths=45069,physical_after=V['rank'],fixed_gap=45069-V['rank'],broader_certified_gap=floor0-V['rank'],witness=V['artifact'],archive_sha=V['raw_sha'],full_exact_brent=K,cases=A,scope='Same fixed common-A grouping/outer over Q, A/B widths 6,24 uniform and C widths at most two values summing exactly82 across seven axes (zero low allowed); arbitrary GL_7(Q) paired C gauge, independent grouped leaf price from pinned cap96 catalogue. Ordinary regrouping, a third width, width totals >82, nonuniform A/B, post-expansion factor deletion, or different prices are outside lower. Not a tensor/global rank lower.')
  (p/'F147-R45-ALL-TWO-LEVEL-C-WIDTH-CERTIFICATE.json').write_text(json.dumps(O,indent=2)+chr(10));print({k:v if k!='cases'else [(u['r'],u['floor'])for u in v]for k,v in O.items()})
  V.update(full_flat_exact=K,two_widths_uniform_AB_catalogue_floor=floor0,two_width_certificate='F147-R45-ALL-TWO-LEVEL-C-WIDTH-CERTIFICATE.json',fixed_width_gap=O['fixed_gap'],broader_certified_gap=O['broader_certified_gap'],no_transfer_control='12x96x82_m45069_Q_F139-exact-no-transfer-certificate.json')
  (p/J).write_text(json.dumps(V,indent=2)+chr(10))
if __name__=='__main__':run()
