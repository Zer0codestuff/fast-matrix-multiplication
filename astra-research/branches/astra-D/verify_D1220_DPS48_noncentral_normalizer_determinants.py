#!/usr/bin/env python3
"""Check evaluation-safety of the concrete exterior basis at both D887 boundaries."""
from pathlib import Path
src=Path('scout_D1195_DPS48_D887_canonical_gauge_pole.py').read_text()
import sys;sys.argv.append('--generic')
exec(src[:src.index('for a in [0,2]:')])
from sympy import Poly,QQ
U0=[]
for vtype in ['removable','infinity']:
   if vtype=='removable':
     u,v=t0+w-1,w;D0=Poly(v0*(v0+2),v0,domain=QQ)
     pin=Path('verify-D1204-DPS48-D887-finite-removable-guard.json')
   else:
     u,v=w,one/t0;D0=Poly(v0+1,v0,domain=QQ)
     pin=Path('verify-D1202-DPS48-D887-infinity-unit-guards.json')
   deps=json.loads(pin.read_bytes())
   for j,a in enumerate((0,2)):
      G=deps[j]
      assert G['a']==a and G['lattice_pivots']==[0,1,2,3]
      assert len(G['stable_components'])==1 and len(G['stable_components'][0])==32
      assert not G['rank1_bad_denoms'] and not G['rank2_bad_denoms']
      assert all('!' not in y[-1] and '!'not in y[-2]for y in G['rank2_scores'])
      L0,R0=source(a,'L_channels'),source(a,'R_channels')
      x=[ord0(sum((x*y for x,y in zip(R0[i],L0[j])),zero))for i,j in product(range(32),repeat=2)]
      assert min(x)>=0 # no slotwise t/G/V factors in the exterior gauge.
      M=L0[:4].T
      z=mat(M).det()
      assert z!=zero
      def unit(x0):
          p=Poly(x0,v0,domain=QQ)
          while p.degree()>0 and p.gcd(D0).degree()>0:p=p.exquo(p.gcd(D0))
          return p.degree()==0
      def LC(p):
          m=min(i[0]for i in p.monoms())
          return Poly(K.to_sympy(p),t).terms()[-1][1]
      n,d=LC(z.numer),LC(z.denom)
      assert unit(n) and unit(d),(vtype,a,n,d)
      rz=ord0(z)
      U0.append(dict(type=vtype,vertex=a,basis0_3_det_order=rz,lowest_num=str(n),lowest_den=str(d),
         edge_min_order=min(x),dependent_sha=sha256(pin.read_bytes()).hexdigest()))
      print(vtype,a,rz,n,d,flush=True)
out=Path('verify-D1220-DPS48-noncentral-normalizer-determinants.json');s=json.dumps(U0,indent=2)+'\n';out.write_text(s);print(sha256(s.encode()).hexdigest())
