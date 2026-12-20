"""Resolve shifted mod-2 nodes by choosing the exact crossing point of the two branches."""
import collections,itertools,json,math
from fractions import Fraction as Q
s=open('fmm_a863_complete_two_adic_fibre_classes.py').read().split('out=collections.defaultdict(list);stats=')[0]
s=s.replace("L=list(NATIVE)+[(tuple(t['u']),tuple(t['v']))for t in F0['exact']]","L=list(NATIVE)+[(tuple(t['u']),tuple(t['v']))for t in F0['exact']]\nF1=json.load(open(f'FMM-A866-ghost-raw-dyad-hensel-free{a.axis}.json'))\nL.extend((tuple(t['u']),tuple(t['v']))for q in F1['branches']for t in q['found'])")
exec(s)
F=json.load(open(f'FMM-A865-two-adic-extra-tangent-rejection-free{a.axis}.json'))
def words(V):
 L=[0]
 for x in V:L+=list(y^x for y in L)
 return L
out=[]
for U in F['branches']:
 if U['complete']:continue
 u,v=int(U['u']),int(U['v']);p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0]
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J]
 QQ,Tn=gf2(X)
 RR=K[u,v];UU=sorted({x for x,y in RR});VV=sorted({y for x,y in RR})
 hit=None
 for x,y in itertools.product(UU,VV):
  DU=directions(KU[y],x,p0);DV=directions(KV[x],y,q0)
  if not DU or not DV or len(DU)+len(DV)!=len(Tn):continue
  if not exact(x,y):continue
  P0=words([bitpair(V,4)[0]for V in DU])[1:];Q0=words([bitpair(V,4)[0]for V in DV])[1:]
  if any(cover(rem2(pair(x0,y0)),QQ)is not None for x0,y0 in itertools.product(P0,Q0)):continue
  # The direction generators were differences with actual points in the fixed other
  # factor line. Thus both families pass through this certified exact center.
  hit=dict(u_basis=[x,*DU],v_basis=[y,*DV],mixed_checks=len(P0)*len(Q0))
  break
 print(a.axis,U['u'],U['v'],'candidates',len(UU)*len(VV),'complete',hit is not None,flush=True)
 out.append(dict(u=U['u'],v=U['v'],done_two_pure_branches=hit is not None,data=hit))
with open(f'FMM-A869-recentered-two-adic-nodes-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,branches=out,complete=all(v['done_two_pure_branches']for v in out)),file,indent=2);file.write('\n')
print('TOTAL',a.axis,sum(v['done_two_pure_branches']for v in out),'/',len(out),flush=True)
