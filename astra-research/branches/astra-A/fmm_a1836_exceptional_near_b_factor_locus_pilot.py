"""Look for a second independent factor-locus obstruction from B quotients."""
from pathlib import Path
import itertools as it,json
import numpy as np
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
from fmm_a1785_projected_bipartite_young_flats import wedge,mod,P
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for j in (0,3):
    A=E[j];U,V=get(A,S);T,d=compact(tensor([W for W in U+V if all(W)]));Z=np.zeros(d,dtype=np.int64)
    for X,q in T.items():Z[X]=mod(q)
    r=0;profile={}
    for b in it.product((0,1,-1),repeat=6):
       if next((x for x in b if x),0)!=1:continue
       k=b.index(1)
       Q=np.eye(6,dtype=np.int64)
       for i in range(6):
          if i!=k:Q[i,k]=-b[i]
       Q=np.delete(Q,k,axis=0)
       r0=wedge(Z,1,Q,1,True);profile[r0]=profile.get(r0,0)+1
       r=max(r,r0)
    print(A['exterior'],'B quotient best',r,'hist',profile,flush=True)
    R.append(dict(E=A['exterior'],max=r,hist=profile))
 with Path('FMM-A1836-exceptional-near-b-factor-locus-pilot-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
