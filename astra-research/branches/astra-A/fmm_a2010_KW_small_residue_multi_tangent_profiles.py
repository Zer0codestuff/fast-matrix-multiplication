"""A2009: 2-pole obstruction on a 9x8x7/12 residual. Exact F2
paired span + one affine Segre tangent, arbitrary depth of both cancelling poles."""
from pathlib import Path
import subprocess,json
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 S,*_=frame();Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[ [decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))
 R=[]
 for row in A['cases']:
  if row['extra']not in ([42,54],[45,57]):continue
  u=0;U=row['actual'][u];assert len(U['groups'])==1
  I=U['groups'][0];r=len(I);S0=K[u]+[S[i]for i in row['extra']];F=[S0[i]for i in I];T=tensor(F);W,d=compact(T)
  assert d==(9,8,7)and r==12
  V=[sum((int(z)%2)<<(t[1]*d[2]+t[2])for t,z in W.items()if t[0]==k)for k in range(d[0])]
  assert rank(V)==9
  s=f'{9} {8} {7} {11}\n'+' '.join(map(str,V))+'\n'
  P=subprocess.run(['./fmm_a2010_KW_small_residue_multi_tangent_profiles'],input=s,text=True,capture_output=True,check=True)
  head,*ans=P.stdout.splitlines();info=list(map(int,head.split()))
  print(row['extra'],d,info,flush=True)
  R.append(dict(I=row['extra'],core_shape=d,profile=info,e2=info[-8:-4],e3=info[-4:],certificate=ans))
 with Path('FMM-A2010-KW25-small-residue-multi-tangent-profiles-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
