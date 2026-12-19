"""All rational p4 three-prefix flags, quotiented by the 23 common-A bundles."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import json,sys,time
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent
sys.path.insert(0,str(p.parent/'astra-D'))
from audit_D38_multilevel_outer_flags import flags
def run():
  n=(2,4,7);f='known/section7/2x4x7-r46-perminov_ZT-b97b60c.json'
  S=next(v for v in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if v.get('file')==f);T=outer_read(n,S)
  H=defaultdict(list)
  for t,X in enumerate(T):
     a=[F(str(v))for v in list(X[0])];z=next(x for x in a if x)
     H[tuple(x/z for x in a)].append(t)
  O=list(H.values());assert len(O)==23 and all(len(K)==2 for K in O)
  ff,z=flags(T,1,(1,2,3))
  U={}
  for m,q in ff:
     V=tuple(next((r for r,M in enumerate(m)if any(not M>>t&1 for t in G)),3)for G in O)
     if V not in U:U[V]=dict(first=V,gauge=q,term_masks=m)
  W=[]
  def dom(v,w):return all(a>=b for a,b in zip(v,w,strict=True))
  for K in sorted(U,key=lambda x:-sum(x)):
     if not any(dom(x,K)for x in W):W.append(K)
  R=dict(outer=f,base=n,groups=O,all_flags=len(ff),group_profiles=len(U),undominated=len(W),provenance=z,profiles=[U[K]for K in W])
  print({k:v for k,v in R.items()if k not in ('groups','profiles')},flush=True)
  (p/'F24-GROUPED-P4-FULL-FLAGS.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run()
