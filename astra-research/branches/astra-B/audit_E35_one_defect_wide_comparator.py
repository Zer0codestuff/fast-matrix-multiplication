"""Reaudit direct mask frontier after the stronger grouped portfolio and closure."""
from pathlib import Path
import json,time,subprocess
from regroup_E35_band_matched import leaves,HERE,E
D0=HERE.parent/'astra-D'
def run():
  start=time.monotonic();D=leaves();A=dict(D)
  def add(s,r):
    K=tuple(sorted(s));A[K]=min(A[K],r)
  for f,k0,k1,U in [('F03-OUTER-COMMON-GROUPING-cap64-mode1.json','dims','rank','wins'),('F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json','dims','rank','largest'),('F08-RAGGED-VS-HOMOGENEOUS-FIXPOINT-cap64.json','dims','rank','all'),('F14-TWO-SIDED-COMPRESSED-STACKED-TAILS-cap64.json','target','rank','all'),('F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json','shape','rank','results')]:
    for W in json.loads((E/f).read_text())[U]:add(W[k0],W[k1])
  for f,k0,k1,U in [('B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json','shape','rank','wins'),('B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json','shape','strong_incidence','results')]:
    for W in json.loads((HERE/f).read_text())[U]:add(W[k0],W[k1])
  for s,r in [((49,96,84),153610),((32,64,57),52500),((32,48,58),41260),((46,92,82),140762),((47,92,82),143137),((49,96,81),151690),((10,48,17),4602),((46,86,57),97233),((49,64,40),56647),((49,64,39),56265),((28,44,49),29648)]:add(s,r)
  for l in (HERE/'B-E35-OUTER-MASK-BAND-CAP64-o5.rows').read_text().splitlines():
    p=list(map(int,l.split()));add(p[:3],p[4])
  for W in json.loads((HERE/'B-E35-MATCHED-OUTER-SHEAR-PALETTE-double.json').read_text())['results']:add(W['shape'],W['old'])
  s=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in A.items())
  T=json.loads(subprocess.check_output([D0/'audit_E_close.run','96','pad','allranks'],input=s,text=True))
  assert len(T)==len(A);T={tuple(V[:3]):V[3]for V in T};assert all(T[K]<=A[K]for K in A)
  (HERE/'B-E35-ONE-DEFECT-WIDE-PRIOR-cap96.txt').write_text(' '.join(str(T[k])for k in sorted(T))+'\n')
  P=HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96.json';J=json.loads(P.read_text())
  V=[]
  for W in J['results']:
    K=tuple(W['sorted_shape']);r=min(W['old'],T[K])
    if W['new']<r:V.append(dict(**W,wider_prior=r,wider_gain=r-W['new']))
  V.sort(key=lambda t:(-t['wider_gain'],t['sorted_shape']))
  out=dict(source=P.name,original=J['improved'],stronger=len(V),sum_wider_gain=sum(W['wider_gain']for W in V),scope='same matched exact placement prices, prior augmented with F08 F14 F44 and audited recent F42 F46 and grouped shears, then closed under padding sums and products',results=V,seconds=time.monotonic()-start)
  (HERE/'B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json').write_text(json.dumps(out,indent=2)+'\n')
  print({k:v if k!='results'else v[:6]for k,v in out.items()},flush=True)
if __name__=='__main__':run()
