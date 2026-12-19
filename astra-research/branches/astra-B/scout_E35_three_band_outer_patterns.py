"""Enumerate exact stencil terms with all three compatible E35 tail holes."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
import json,time,sys
from regroup_E35_band_matched import leaves,HERE,E
sys.path.insert(0,str(E))
from scout_E35_one_defect_outer_frontier import local,r1,weak,check,support,read,ROOT,RULES,winograd_certificate

def run(cap=96):
    t0=time.monotonic();L=leaves();base=dict(L)
    for f,k0,k1,U in [('B-E35-ONE-DEFECT-OUTER-FRONTIER-cap96-wider.json','sorted_shape','new','results'),('B-E51-TWO-COHORT-OUTER-FRONTIER-cap96.json','sorted_shape','new','results'),('B-E35-MATCHED-GROUPED-SHEAR-PALETTE-double.json','shape','strong_incidence','results')]:
      for W in json.loads((HERE/f).read_text())[U]:
        X=tuple(sorted(W[k0]));base[X]=min(base[X],W[k1])
    for W in json.loads((E/'F44-UNIFORM-CROSS-GROUP-PORTFOLIO-cap96.json').read_text())['results']:
        X=tuple(W['shape']);base[X]=min(base[X],W['rank'])
    S=json.loads((HERE/'B-E35-OUTER-RECTANGULAR-MASKS-sources.json').read_text())
    lib={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}
    ans=[];hits=0;checks=0;U0={};excluded=[]
    for F0 in S:
      f=F0['file'];Q=tuple(F0['shape'])
      if max(Q)>5 or min(Q)<=1:continue
      if f in ('Strassen','Winograd'):
        O=RULES if f=='Strassen'else winograd_certificate()['outer_signs']
        O=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in O)
      else:
        O=tuple(tuple(tuple(F(str(v))for v in R)for R in T)for T in read(Q,lib[f]))
      try:check(O,Q)
      except AssertionError:excluded.append(f);continue
      T=support(O,Q);hpc=0
      def hit(G,h):
        for k in range(3):
          p=(k+1)%3
          if not any((h[k]>>i)&1 for i,j in G[k])or not any((h[p]>>j)&1 for i,j in G[k]):return False
          if any((h[k]>>i)&(h[p]>>j)&1 for i,j in G[k]):return False
        return True
      for H in product(*(range(1,(1<<q)-1)for q in Q)):
        T0=[i for i,G in enumerate(T)if hit(G,H)]
        if not T0:continue
        hits+=len(T0);checks+=1;hpc+=len(T0)
        for d in range(4,cap//max(Q)//2+2):
          for a0 in range(3):
            total=tuple(2*d+int(i!=a0)for i in range(3));B=tuple(q*(n-1)+h.bit_count()for n,q,h in zip(total,Q,H,strict=True))
            if max(B)>cap:continue
            R=tuple(tuple(n-1+(h>>i&1)for i in range(q))for n,q,h in zip(total,Q,H,strict=True))
            V=[local(L,G,R)for G in T];candidate=sum(b for a,b,w in V);patched=candidate;fix=[]
            for j in T0:
                a,b,c=V[j]
                assert c and c['leaf']==total or a==b
                r=r1(d)-2*d-2
                if b<=r:continue
                patched-=b-r;fix.append((j,total,b,r))
            X=tuple(sorted(B));old=min(base[X],candidate)
            if patched<old and (X not in U0 or patched<U0[X]['rank']):
              U0[X]=dict(shape=B,sorted=X,old=old,rank=patched,saving=old-patched,outer=f,high=H,widths=R,repair=fix)
      if hpc:ans.append((f,Q,hpc))
    winners=sorted(U0.values(),key=lambda z:(-z['saving'],z['shape']))
    J=dict(cap=cap,tested_support_patterns=checks,triple_holes=hits,stencils=ans,excluded_nonexact=excluded,strict=len(winners),winners=winners,seconds=time.monotonic()-t0,scope='balanced widths + all proper high masks, one extra weak A band added to exact opposite-leg strong dual when all three corners absent; subset palette outer axes at most five')
    (HERE/f'B-E35-THREE-BAND-OUTER-PATTERNS-cap{cap}.json').write_text(json.dumps(J,indent=2)+'\n')
    print({k:v if k not in ('stencils','winners')else v[:8]for k,v in J.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 96)
