"""Reconstruct all rank314/315 intermediate states of the constructive crossed-313 path."""
from pathlib import Path
import argparse,json,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import read
from fmm_a519_targeted_three_residual_plus_seam import paths,mod,norm0
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('variants',type=Path);p.add_argument('out',type=Path);a=p.parse_args();d=json.loads(a.source.read_bytes());q=d['verified']['seam']['construction'];F=list(next(iter(read(Path(q['file'])))));G=set(next(iter(read(Path(d['verified']['seam']['path'])))));E=coeff(F,49,63,63);I=q['active'];i,j,k0,p0=I;k=q['axis'];best=None
 for A,u,c0,t0 in paths(F,i,j,k):
  if list(t0)!=q['first']:continue
  for B,v,c1,t1 in paths(A,u,k0,k):
   if list(t1)!=q['second'] or c0+c1!=q['added'] or [v,p0,k]!=q['last_flip'][:3]:continue
   C=B.copy();x,y=mod(C[v],C[p0],k,q['last_flip'][3],False);C[v],C[p0]=x,y;R=[F,norm0(A),norm0(B),norm0(C)];
   cur=list(R[-1]);
   for i1,j1,k1,d1 in q['cont']:
    x,y=mod(cur[i1],cur[j1],k1,d1,False);cur[i1],cur[j1]=x,y;cur=list(norm0(cur));R.append(cur)
   if set(cur)==G:best=R;break
  if best is not None:break
 assert best is not None;R=[];same=set(F)
 for i,L in enumerate(best):
  assert coeff(L,49,63,63)==E;R.append(dict(rank=len(L),terms=L,stage=i,witness=q));same&=set(L)
 J=json.loads(a.variants.read_bytes());R+=J['states'];print('exact sequence',[len(q)for q in best],'total moving',313-len(same),'with 313 alternatives',len(R),flush=True);
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=J['base'],variants=str(a.variants),states=R,trajectory=[len(q)for q in best],trajectory_moving=313-len(same),scope='Replays documented zero/two-penalty plus-and-flip trajectory in exact coordinates, independently expanding every state. Higher-rank intermediate terms deliberately retained only as dictionary atoms, not candidate records.'),fp,separators=(',',':'));fp.write('\n')
if __name__=='__main__':main()
