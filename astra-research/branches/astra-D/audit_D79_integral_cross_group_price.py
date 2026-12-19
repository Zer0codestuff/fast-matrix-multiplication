"""Transfer independently checked F40 move to uniform-axis Z price charts."""
from pathlib import Path
from collections import Counter
from math import lcm
import json,sys,time
from sympy import Matrix,zeros
from audit_D58_integral_ragged_group_prices import D,N,base,closure,loop,shape
from audit_E_F03_common_factor import E,extract

P=E/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json';J=json.loads(P.read_text());S=min(J['results'],key=lambda t:t['rank']);Q=(2,4,7);r=J['axis_cut'];T,h=extract(J['source'],Q);R=[];Z=[]
A,B=[Matrix(x)for x in J['axes']];C=Matrix(S['gauge']);U=C.inv()[:r,:];V=C[:,:r];A0=A.inv();B0=B.inv();Raw=[];At=[]
for i,j in J['groups']:
 X=[];M=zeros(4*r,r*2)
 for h in (i,j):
  P0,Y,Z=[Matrix(Q[e],Q[(e+1)%3],lambda a,b:T[h][e].get((a,b),0))for e in range(3)];w=next(x for x in P0 if x);X.append(P0/w);M+=w*Matrix(list(Y*V))*Matrix(list(U*Z)).T
 assert X[0]==X[1];At.append(X[0]);Raw.append(M)
High=Raw[:];
for z in S['changes']:
 M=Matrix(z['left'])*Matrix(z['right']);i=z['pivot'];High[i]=High[i]+int(z['negative'])*M
 for j,k in z['receivers']:High[j]=High[j]+int(k)*M
assert all(x.q==1 for U in High for x in U) and all(U.rank()==z for U,z in zip(High,S['new_ranks'],strict=True));
for a,b in ((a,b)for a in range(2)for b in range(4)):
 assert sum((X[a,b]*(M-N)for X,M,N in zip(At,High,Raw,strict=True)),zeros(4*r,r*2))==zeros(4*r,r*2)

def run():
 t=time.time();Z,_,_=loop(base,False);Z,_,_=loop(Z,True)
 for name in ('audit_D59_integral_joint_ragged_result.json','audit_D60_integral_group_p4_budget_result.json'):
  for z in json.loads((D/name).read_text())['cases']:q=tuple(z['shape']);Z[q]=min(Z[q],z['rank'])
 for W in json.loads((D/'audit_D62_price_strong_p7_flags_result.json').read_text())['results']:
  if W['ring']=='Z':
   for z in W['cases']:q=tuple(z['shape']);Z[q]=min(Z[q],z['rank'])
 Z=closure(Z);J0=json.loads((E/'F37-P7-PRICE-INDEPENDENT-CHANNEL-ATLAS-r5-step1.json').read_text())['profiles'];G0={tuple(z['profile'])for z in J0 if abs(Matrix(z['G']).det())==1 and all(v.q==1 for v in Matrix(z['G']))};raw=S['new_ranks'];O=[];X0=[]
 for a in range(1,N//2+1):
  for b in range(1,N//4+1):
   for z in range(7+r,N+1,7):
    n=z//7;K=[Z[shape((a,b,2*n+h))]for h in range(3)];plan=sum(K[v]for v in raw);same=min(sum(K[v]for v in W)for W in G0);q=shape((2*a,4*b,z));leafc=Counter(raw)
    if plan<same:
     m=dict(shape=q,orientation=(2*a,4*b,z),prior=Z[q],same_no_cross_group=same,rank=plan,leaf_histogram=[((a,b,2*n+k),v,K[k])for k,v in sorted(leafc.items())]);X0.append(m)
     if plan<Z[q]:O.append(m)
 O.sort(key=lambda z:-(z['prior']-z['rank']));P0=D/'audit_D79_integral_cross_group_price_result.json';P0.write_text(json.dumps(dict(scope='same audited F40 physical high tensor, verified raw high integer matrices and exact rank; uniform A/B axes, integral dimensions cap48, strongest D58/D59/D60/D62 matched prior and F37 same shape no-cross ring control',old_high_profile=S['raw_ranks'],new_high_profile=raw,strict_over_ring_native=len(O),strict_over_F37_price_same_chart=len(X0),cases=O[:100],examples=sorted(X0,key=lambda z:-(z['same_no_cross_group']-z['rank']))[:15],elapsed=time.time()-t),indent=2)+'\n');print({k:v if k not in ('cases','examples')else v[:8]for k,v in json.loads(P0.read_text()).items()},flush=True)
if __name__=='__main__':run()
