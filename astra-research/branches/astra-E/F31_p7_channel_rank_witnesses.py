"""Exact high-channel dyad rank at actual paired p7 gauges (Q)."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product
import sys,json,time
from flint import fmpq_mat
from sympy import Matrix,eye
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
P=Path(__file__).parent;D=P.parent/'astra-D'
def C(M):return fmpq_mat([[str(z)for z in R]for R in M])
def scout():
  q=(2,4,7);f='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json';src=next(z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')==f)
  Z=outer_read(q,src); M=[(C(x.tolist()),C(y.tolist()),C(z.tolist()))for x,y,z in Z]
  G=defaultdict(list);W=[]
  for i,(A,_,__)in enumerate(M):
    z=next(x for x in A.entries()if x);G[tuple(map(str,(A/z).entries()))].append(i);W.append(z)
  Q=list(G.values());assert all(len(p)==2 for p in Q)and len(Q)==23
  pri=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
  def audit(gauges,r,ww=None):
    A0,B0,G0=[C(z)for z in gauges];J=G0.inv();X=C([[G0[i,j]for j in range(r)]for i in range(7)]);Y=C([[J[i,j]for j in range(7)]for i in range(r)]);assert X.ncols()==r and Y.nrows()==r
    ranks=[];cnt=0;cnt2=0
    for i,j in Q:
       U,V=[(M[k][1]*X).entries() for k in (i,j)]; S,T=[(Y*M[k][2]).entries()for k in (i,j)]
       uh,uv=any(U)and any(S),any(V)and any(T);s=int(uh)+int(uv);v=s
       if s==2:
          c1=C([U,V]).rank();c2=C([S,T]).rank();v=min(c1,c2)
          if c1==c2==1:
             if not any(W[i]*x*s0+W[j]*y*t0 for (x,y),(s0,t0) in product(zip(U,V),zip(S,T))):v=0
       ranks.append((i,j,s,v))
       if ww:
          m,n,h=ww;N=h[-1]
          AI=A0.inv(); aa=[]
          for t in (i,j):
             A=(AI*M[t][0]*B0);Z=J*M[t][2]*A0
             aa.append(min(max(m[k]for k in range(2)if any(A[k,u]for u in range(4))),max(m[k]for k in range(2)if any(Z[u,k]for u in range(7)))))
          a,b=max(aa),n[0]
          cnt+=pri[tuple(sorted((a,b,2*N+s)))];cnt2+=pri[tuple(sorted((a,b,2*N+v)))];
    z=dict(uncorrected=dict(Counter(k[2]for k in ranks)),compressed=dict(Counter(k[3]for k in ranks)),drops=[k for k in ranks if k[2]>k[3]])
    if ww:z['prior']=cnt;z['new']=cnt2
    return z
  ans=[]
  for D0 in json.loads((D/'audit_D61_group_p7_price_independent_result.json').read_text()):
    r=D0['threshold']
    for pr,w in D0['exact_Q_full_frontier']:
        if isinstance(w,dict):G=w['M']
        else:
            i,j,t,k=w;E=eye(7);E[i,j]=F(t);z=[i for i in range(7)if k>>i&1]+[i for i in range(7)if not k>>i&1];assert len(z)==7 and k.bit_count()==r
            G=E[:,z].tolist()
        v=audit([eye(2).tolist(),eye(4).tolist(),G],r); assert (v['uncorrected'].get(2,0),v['uncorrected'].get(0,0))==tuple(pr),(v,pr,w)
        ans.append(dict(kind='D61',cut=r,profile=pr,result=v))
  for z in json.loads((D/'audit_D64_joint_p2_p7_exact_price_result.json').read_text())['ranks']:
    r=z['orientation'][-1]%7;v=audit(z['gauges'],r,z['partitions']);assert v["prior"]==z["rank"],(v,z["rank"]);ans.append(dict(kind='D64',shape=z['orientation'],cut=r,result=v))
  (P/'F31-P7-EXACT-CHANNEL-GAUGE-WITNESSES.json').write_text(json.dumps(ans,indent=2)+'\n')
  for h in ans:print(h)
if __name__=='__main__':scout()
