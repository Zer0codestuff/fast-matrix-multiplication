"""Neutral/uphill p4 seed family followed by exact simultaneous p2/p7 label optimization."""
from collections import Counter
from itertools import product
import json,sys,time,subprocess
from audit_D65_joint_all_axes_coordinate_descent import D,E,D0,G2,group,transform,prices,shape,check,adjust_b,adjust_ac
from audit_D64_joint_p2_p7_exact_price import G1,Cw


def run(cases):
 J0=json.loads((D/'audit_D65_joint_all_axes_coordinate_descent_result.json').read_text())['cases'];N=96;W0=[];tm=time.time()
 for a,b,c in cases:
  R=next(y for y in J0 if y['orientation']==[a,b,c])['final'];T=group(transform(R['gauges']),R['partitions']);L=[[prices[shape((x,w,z))]for w in range(1,b+1)]for x,y,z in T];q=c%7;C0=json.loads((D/f'audit_D63_p7_labeled_atlas-r{q}_result.json').read_text())['profiles']
  # For each of 666 p4 extents profiles, retain the exact width optimum at the old A/C gauges.
  P=[' '.join(map(str,(b,4,23,1,*(v for s in L for v in s),*g)))for g,H in G2]
  O=subprocess.check_output([str(D/'audit_D43_exact_axis_budget_dp.run')],input='\n'.join(P)+'\n',text=True).splitlines();B0={}
  for (h,G),l in zip(G2,O,strict=True):
   v,j,*w=map(int,l.split());g=tuple(w[i]for i in h);assert v==sum(A[x-1]for A,x in zip(L,g,strict=True));B0.setdefault(g,(v,G,w,'exact old-A/C p4 optimum'))
  # Include nonoptimal near-balanced budgets; distinct group B widths represent distinct joint objectives.
  m=b//4;U=[]
  def r0(t,R,k):
   if len(t)==3:
    if max(1,m-4)<=R<=k:U.append(tuple(t+[R]))
    return
   for i in range(max(1,m-4),min(k,m+4,R-(3-len(t)))+1):r0(t+[i],R-i,i)
  r0([],b,b)
  for w in U:
   for h,G in G2:
    g=tuple(w[i]for i in h)
    if g not in B0:B0[g]=(sum(A[x-1]for A,x in zip(L,g,strict=True)),G,w,'near balanced candidate')
  options=sorted(B0.items(),key=lambda z:(z[1][0],z[0]));sel=options[:160]
  print('shape',a,b,c,'B candidates',len(B0),'selected',len(sel),'cost range',[sel[0][1][0],sel[-1][1][0]],flush=True)
  lines=[f'{N} {a} {c} {len(G1)} {len(C0)} {len(sel)} {R["rank"]}', ' '.join(str(prices[k])for k in sorted(prices))]
  lines+=[' '.join(map(str,t))for t,G in G1];lines+=[' '.join(map(str,z['profile']))for z in C0];lines+=[' '.join(map(str,z))for z,t in sel]
  vals=[tuple(map(int,l.split()))for l in subprocess.check_output([str(D/'audit_D67_p4_seed_joint_p2_p7.run')],input='\n'.join(lines)+'\n',text=True).splitlines()]
  assert vals;k,i,m,x,y=vals[0];g0=G1[x][1];ring,G=Cw(q,C0[y]);g1,w=sel[i][1][1:3];g2=[[str(v)for v in z]for z in G.tolist()];r=c//7
  S=check([g0,g1,g2],[[a-m,m],w,[r+int(i<q)for i in range(7)]],k)
  V=S;U0=[]
  for h in range(6):
   X=adjust_b(V,b);Y=adjust_ac(X,a,c)
   if X['rank']<V['rank']:U0.append(X)
   if Y['rank']<X['rank']:U0.append(Y)
   if Y['rank']==V['rank']:break
   V=Y
  out=dict(orientation=[a,b,c],shape=shape((a,b,c)),prior_alternating=R['rank'],seed_cost_at_old_AC=sel[i][1][0],seed_source=sel[i][1][3],B_unique_candidates=len(B0),B_jointly_repriced=len(sel),exact_seed=S,final=V,elapsed=time.time()-tm);W0.append(out);print(out,flush=True)
  (D/'audit_D67_p4_seed_joint_p2_p7_result.json').write_text(json.dumps(W0,indent=2)+'\n')
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
