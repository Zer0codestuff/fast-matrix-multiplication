"""Pack exact outer coefficients' support plus strong rank comparator."""
from pathlib import Path
import json,sys
from regroup_E35_band_matched import leaves,HERE,E
sys.path.insert(0,str(E))
from E48_outer_flag_gauges import read
from five_cut_transport import ROOT
from replay_E51_coupled_51x62x62 import RULES,winograd_certificate

def run():
  A=leaves();B=dict(A)
  P=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text())
  for W in (*P['wins'],*json.loads((E/'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json').read_text())['largest']):
    t=tuple(sorted(W['dims']));B[t]=min(B[t],W['rank'])
  for f in ('B-E35-STRONG-RAGGED-BAND-REMATCH-CAP64-broad-placements.json','B-E51-BONDED-LEAF-CLOSURE-cap64-wide-final.json'):
    J=json.loads((HERE/f).read_text())
    for W in J.get('wins',[]):
      if isinstance(W,dict):
        t=tuple(sorted(W['shape']));B[t]=min(B[t],W.get('rank',W.get('new',B[t])))
  # Older fit comparator may use more than the cut grammar; A is available leaf rank,
  # B is the top-level comparator including budget partitions/shared groups.
  n=64;dims=[(a,b,c)for a in range(1,n+1)for b in range(a,n+1)for c in range(b,n+1)]
  lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
  S=[dict(shape=[2,2,2],file='Strassen'),dict(shape=[2,2,2],file='Winograd')]
  T=[RULES,winograd_certificate()['outer_signs']]
  T=[[(u,v,(w[0],w[2],w[1],w[3]))for u,v,w in U]for U in T]
  for R in P['sources']:
    if max(R['shape'])>6:continue
    try:U=read(R['shape'],lib[R['file']])
    except (KeyError,ValueError,TypeError):continue
    S.append(dict(shape=R['shape'],file=R['file']))
    T.append(tuple(tuple(list(V)for V in W)for W in U))
  path=HERE/'B-E35-OUTER-RECTANGULAR-MASKS.in'
  with path.open('w')as f:
    print(n,len(S),file=f);print(*(A[q]for q in dims),file=f);print(*(B[q]for q in dims),file=f)
    for S0,U in zip(S,T,strict=True):
      Q=S0['shape'];print(*Q,len(U),file=f)
      for W in U:
        for i,V in enumerate(W):
          assert len(V)==Q[i]*Q[(i+1)%3]
          print(sum(1<<j for j,v in enumerate(V)if v),end=' ',file=f)
        print(file=f)
  (HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').write_text(json.dumps(S,indent=2)+'\n')
if __name__=='__main__':run()
