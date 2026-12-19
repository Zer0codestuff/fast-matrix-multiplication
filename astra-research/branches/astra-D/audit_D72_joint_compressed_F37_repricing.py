"""Independent exact compressed atlas replay; joint positive A widths and selected B width seeds."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json,sys,time,subprocess
from sympy import Matrix,eye
from audit_D65_joint_all_axes_coordinate_descent import D,E,G2,group,transform,prices,shape
from audit_D64_joint_p2_p7_exact_price import G1,Cw
from audit_D57_common_group_missing_axis import Q,A,groups
from audit_D57_common_group_missing_axis_two_shears import exact

P=E/'F37-P7-PRICE-INDEPENDENT-CHANNEL-ATLAS-r5-step1.json';J=json.loads(P.read_text());assert [tuple(x)for x in J['groups']]==groups and J['threshold']==5

def prop(x,y):
 if not any(x)or not any(y):return None
 j=next(i for i,v in enumerate(x)if v)
 if not y[j]:return None
 s=y[j]/x[j];return s if all(y==s*x for x,y in zip(x,y,strict=True))else None

def highprofile(G,r=5):
 H=Matrix(G);I=H.inv();B=[];C=[];W=[]
 for U,V,T in A:
  B.append(tuple(F(str(v))for v in (Matrix(4,7,lambda i,j:V.get((i,j),0))*H)[:,:r]));C.append(tuple(F(str(v))for v in (I*Matrix(7,2,lambda i,j:T.get((i,j),0)))[:r,:]));W.append(U)
 R=[]
 for i,j in groups:
  s0=min(W[i]);s=F(W[j][s0],W[i][s0]);assert all(W[j][k]==s*v for k,v in W[i].items());x,y,p,q=B[i],B[j],C[i],C[j]
  u=any(x)and any(p);v=any(y)and any(q)
  if not u or not v:R.append(int(u)+int(v));continue
  a,b=prop(x,y),prop(p,q)
  if a is None and b is None:R.append(2)
  elif a is None or b is None:R.append(1)
  else:R.append(int(1+s*a*b!=0))
 return tuple(R)


def cert_pool():
 F0={};M0={}
 for z in J['profiles']:
  P=highprofile(z['G']);assert P==tuple(z['profile']);F0.setdefault(P,('E-F37',z['G']));M0[str(Matrix(z['G']).det())]=M0.get(str(Matrix(z['G']).det()),0)+1
 for z in json.loads((D/'audit_D63_p7_labeled_atlas-r5_result.json').read_text())['profiles']:
  P=tuple(z['profile']);F0.setdefault(P,('D63',z))
 for z in json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text()):
  if z['orientation'][2]%7!=5:continue
  G=z['final']['gauges'][2];P=highprofile(G);F0.setdefault(P,('D67',G))
 print('F37 independent 323 exact ranks, determinants',M0,'union profiles',len(F0),flush=True)
 F1={p:z for p,z in F0.items()if not any(q!=p and all(x<=y for x,y in zip(q,p,strict=True))for q in F0)}
 print('joint Pareto',len(F1),flush=True)
 return list(F1.items())

def selected(p,G,ww,R):
 T=transform(G);S=group(T,ww);n=ww[2][0]-1;C=highprofile(G[2]);assert all(x<=y for x,y in zip(C,p));P0=Counter((a,b,2*n+c)for (a,b,_),c in zip(S,C,strict=True));price=sum(prices[shape(k)]*s for k,s in P0.items())
 return dict(rank=price,partitions=ww,gauges=G,det=[str(Matrix(g).det())for g in G],outer_exact=exact(T),high_channel_profile=C,leaf_histogram=[(k,v,prices[shape(k)])for k,v in sorted(P0.items())],repriced_atlas_origin=R)

def run(cases):
 C0=cert_pool();N=96;W0=[];tm=time.time();seeds=json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text());
 for a,b,c in cases:
  R=next(y for y in seeds if y['orientation']==[a,b,c])['final'];m=c//7;C0x=highprofile(R['gauges'][2]);T=[(a,b,2*m+q)for (a,b,z),q in zip(group(transform(R['gauges']),R['partitions']),C0x,strict=True)];L=[[prices[shape((a,w,c))]for w in range(1,b+1)]for a,d,c in T];
  P=[' '.join(map(str,(b,4,23,1,*(v for s in L for v in s),*g)))for g,H in G2];O=subprocess.check_output([str(D/'audit_D43_exact_axis_budget_dp.run')],input='\n'.join(P)+'\n',text=True).splitlines();B0={}
  for (h,G),l in zip(G2,O,strict=True):
   v,j,*w=map(int,l.split());g=tuple(w[i]for i in h);assert v==sum(A[x-1]for A,x in zip(L,g,strict=True));B0.setdefault(g,(v,G,w,'exact current-A/C compressed prices'))
  k=b//4;U=[]
  def r0(t,R,k0):
   if len(t)==3:
    if max(1,k-4)<=R<=k0:U.append(tuple(t+[R]))
    return
   for i in range(max(1,k-4),min(k0,k+4,R-(3-len(t)))+1):r0(t+[i],R-i,i)
  r0([],b,b)
  for w in U:
   for h,G in G2:
    g=tuple(w[i]for i in h)
    if g not in B0:B0[g]=(sum(A[x-1]for A,x in zip(L,g,strict=True)),G,w,'near balanced p4 seed')
  B1=list(sorted(B0.items(),key=lambda z:(z[1][0],z[0])))[:160];o0=R['rank'];
  V=[f'{N} {a} {c} {len(G1)} {len(C0)} {len(B1)} {o0}',' '.join(str(prices[k])for k in sorted(prices)),*[' '.join(map(str,t))for t,G in G1],*[' '.join(map(str,t))for t,z in C0],*[' '.join(map(str,t))for t,z in B1]]
  print('shape',a,b,c,'selected B seeds',len(B1),flush=True)
  F=[tuple(map(int,l.split()))for l in subprocess.check_output([str(D/'audit_D67_p4_seed_joint_p2_p7.run')],input='\n'.join(V)+'\n',text=True).splitlines()];k,i,s,x,y=F[0];g0=G1[x][1];p,(origin,g2)=C0[y];
  if origin=='D63':z,g2=Cw(c%7,g2);g2=[[str(v)for v in row]for row in g2.tolist()]
  g1,w=B1[i][1][1:3];shape0=(a,b,c);S=selected(p,[g0,g1,g2],[[a-s,s],w,[m+int(i<c%7)for i in range(7)]],origin);assert S['rank']<=k
  W0.append(dict(shape=shape(shape0),orientation=shape0,prior_D67=o0,repriced_candidates=len(B1),channel_atlas_size=len(C0),result=S));print(W0[-1],time.time()-tm,flush=True)
  (D/'audit_D72_joint_compressed_F37_repricing_result.json').write_text(json.dumps(W0,indent=2)+'\n')
if __name__=='__main__':run([tuple(map(int,s.split(',')))for s in sys.argv[1:]])
