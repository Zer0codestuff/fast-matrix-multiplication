"""Reproduce the exact ordinary closure witnesses behind the strongest indirect wins."""
from pathlib import Path
import json,time,subprocess
from regroup_E35_band_matched import HERE
D=HERE.parent/'astra-D';N=96
K=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
def run():
  start=time.monotonic();P=HERE/'B-MASK-PROJECTION-MATCHED-PRIOR-cap96.txt'
  B=dict(zip(K,[(int(x),1)for x in P.read_text().split()],strict=True));A=dict(B);R={}
  for f,s in [
    ('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json',2),
    ('B-E35-NESTED-BAND-OUTER-FRONTIER-cap96.json',3),
    ('B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json',4)]:
    for W in json.loads((HERE/f).read_text())['results']:
      k=tuple(W['sorted_shape']);r=W['new']
      if r<A[k][0]:A[k]=(r,s);R[(k,s)]=dict(source=f,details=W)
  H=json.loads((HERE/'B-MASK-PROJECTION-FIXEDPOINT-cap96.json').read_text())
  def data(X):return ''.join(f'{a} {b} {c} {x} {n}\n'for (a,b,c),(x,n) in X.items())
  matchcmd=[D/'audit_E_close.run',str(N),'pad','allranks']
  C={tuple(q[:3]):q[3]for q in json.loads(subprocess.check_output(matchcmd,input=data(A),text=True))}
  indirect=sorted(((k,B[k][0],r,B[k][0]-r)for k,r in C.items()if r<A[k][0]),key=lambda t:(-t[-1],t[0]))
  G=[tuple(q[0])for q in H['biggest'][:4]]+[q[0]for q in indirect[:5]]
  cmd=[D/'audit_E_close.run',str(N),'pad',*('x'.join(map(str,k))for k in G)]
  def replay(X):
    inp=''.join(f'{a} {b} {c} {x} {n}\n'for (a,b,c),(x,n) in X.items())
    return json.loads(subprocess.check_output(cmd,input=inp,text=True))['rows']
  prior=replay(B);new=replay(A)
  def proof(T):
    a,b,c,m,*V=T;k=(a,b,c)
    if not V:return dict(shape=k,rank=(A if m>1 else B)[k][0]if m else a*b*c,source_class=m,**R.get((k,m),{}))
    W=list(map(proof,V));v=[w['rank']for w in W];r=v[0] if m==-1 else v[0]+v[1]if m==-2 else v[0]*v[1]
    return dict(shape=k,rank=r,op={-1:'crop',-2:'split',-3:'product'}[m],children=W)
  P={}
  for Q,O,T in zip(G,prior,new,strict=True):
    a=proof(O[1]);b=proof(T[1]);assert a['rank']==O[0] and b['rank']==T[0] and b['rank']<a['rank']
    P['x'.join(map(str,Q))]=dict(shape=Q,prior=a,new=b,gain=a['rank']-b['rank'])
  doc=dict(scope='same ordinary closure proven trees roots, prior with identical older comparator source records, leaves use exact shape bounds from masked hierarchy catalog',records=P,indirect_count=len(indirect),indirect_top=indirect[:20],secs=time.monotonic()-start)
  (HERE/'B-MASK-PROJECTION-FIXEDPOINT-PROVENANCE-cap96.json').write_text(json.dumps(doc,indent=2)+'\n')
  for k,W in P.items():print(k,W['prior']['rank'],W['new']['rank'],W['gain'],W['new'].get('op'),flush=True)
if __name__=='__main__':run()
