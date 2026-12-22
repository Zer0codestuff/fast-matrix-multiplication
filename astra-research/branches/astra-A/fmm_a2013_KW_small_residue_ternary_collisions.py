"""Exact ternary paired-span pilot via rank-two collisions only."""
from pathlib import Path
import subprocess,json
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact

def data():
 S,*_=frame()
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[decode(w)for w in f]for f in Z['core_original']]
 A=json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))
 for row in A['cases']:
  if row['extra']not in ([42,54],[45,57]):continue
  U=row['actual'][0];assert len(U['groups'])==1
  I=U['groups'][0];S0=K+[S[i]for i in row['extra']];F=[S0[i]for i in I];T=tensor(F);W,d=compact(T)
  assert d==(9,8,7)and len(F)==12 and all(z.denominator==1 for z in W.values())
  V=[[[int(W.get((a,b,c),0))for c in range(d[2])]for b in range(d[1])]for a in range(d[0])]
  yield row['extra'],d,V

def main():
 R=[]
 keys='slice_dim rows columns native_rankone_rays native_span_rank ranktwo_rays ranktwo_outside_native productive_rays max_flag_rank plane_count max_plane_rank eligible_planes heavy_rays win'.split()
 for I,d,V in data():
  rows=[]
  for X in V:
   rows.extend(sum((z%3==v)<<(i*d[2]+j)for i,row in enumerate(X)for j,z in enumerate(row))for v in (1,2))
  s=' '.join(map(str,(*d,*rows)))+'\n'
  P=subprocess.run(['./fmm_a2013_KW_small_residue_ternary_collisions'],input=s,text=True,capture_output=True,check=True)
  profile=dict(zip(keys,map(int,P.stdout.split()),strict=True))
  covered=profile['native_span_rank']<=d[0]-3 and profile['heavy_rays']==0
  R.append(dict(I=I,shape=d,profile=profile,all_planes_covered=covered,rank_lower=12 if covered and not profile['win']else None))
  print(R[-1],flush=True)
 with Path('FMM-A2013-KW-small-residue-ternary-collisions-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
