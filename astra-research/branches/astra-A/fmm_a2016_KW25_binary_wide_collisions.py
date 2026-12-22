"""A2016. Wider finite-field paired collision geometry, no ambient enumeration."""
from pathlib import Path
import subprocess,json
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact, marginal_pivots
from fmm_a1992_KW_rank153_F2_mod4_audit import rank,inds
from fmm_a2007_KW_small_residue_binary_quotient import coeffs,lift
from itertools import product

def main():
 S,*_=frame()
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[ [decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new')]
 A=json.load(open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json'))
 already={tuple(x['I'])for x in json.load(open('FMM-A2005-KW25-small-exact-pin-geometry-result.json'))if any(o['proof']for o in x['charts'])}
 R=[]
 keys='slice_dim excess native_rays native_span_rank ranktwo_rays ranktwo_outside_native productive_rays max_flag_rank plane_count max_plane_rank eligible_planes heavy_rays win complete'.split()
 for row in A['cases']:
  if row['lower']!=24 or tuple(row['extra'])in already:continue
  for u,U in enumerate(row['actual']):
   assert len(U['groups'])==1
   I=U['groups'][0];r=len(I);S0=K[u]+[S[i]for i in row['extra']];F=[S0[i]for i in I];T=tensor(F);W,d=compact(T);M=marginal_pivots(T)
   for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    if d[a]*d[b]>127 or r-1-d[h]<0 or r-1-d[h]>2 or d[a]>15 or d[b]>15:continue
    V=[sum((int(z)%2)<<(t[a]*d[b]+t[b])for t,z in W.items()if t[h]==k)for k in range(d[h])]
    assert all(z.denominator==1 for z in W.values())
    if rank(V)!=d[h]:continue
    vals=[t for x in V for t in (x&((1<<64)-1),x>>64)]
    s=' '.join(map(str,(d[h],d[a],d[b],r-1-d[h],*vals)))+'\n'
    P=subprocess.run(['./fmm_a2016_KW25_binary_wide_collisions'],input=s,text=True,capture_output=True,check=True)
    head,*ans=P.stdout.splitlines();info=dict(zip(keys,map(int,head.split()),strict=True))
    out=dict(I=row['extra'],chart=u,shape=d,mode=h,profile=info,target=r-1)
    print(out,flush=True);R.append(out)
    if not ans:continue
    def fact(line):
     x,y=map(int,line.split());z=x+(y<<64);bl=(1<<d[(h+2)%3])-1;a=b=0
     for i in range(d[(h+1)%3]):
      y=(z>>(i*d[(h+2)%3]))&bl
      if y:assert b==0 or b==y;b=y;a|=1<<i
     return a,b,z
    X=[fact(k)for k in ans];C=coeffs(X,V);G=[]
    for i,(y,z,_)in enumerate(X):
     w0=sum(((v>>i)&1)<<j for j,v in enumerate(C))
     Q=[0]*3
     for k,w in zip((h,a,b),(w0,y,z)):Q[k]=lift(w,F,k,M[k])
     if all(Q):G.append(Q)
    rem=[z for i,z in enumerate(S0)if i not in set(I)]
    U0=[t for i,t in enumerate(S)if i not in set(Z['moved_old']+row['extra'])]+rem
    A0=[[sum((int(v)%2)<<i for i,v in w.items())for w in t]for t in U0]+G
    Y=[[0]*36 for _ in range(36)]
    for x,y,z in A0:
     for i,j in product(inds(x),inds(y)):Y[i][j]^=z
    assert all(Y[a][b]==((1<<((b%6)*6+a//6))if a%6==b//6 else 0)for a in range(36)for b in range(36))
    assert len(A0)<=152
    f=Path(f'FMM-A2016-KW-verified-F2-r{len(A0)}.txt')
    with f.open('x')as file:
     file.write(f'6 6 6 {len(A0)}\n')
     for z in A0:file.write(' '.join(map(str,z))+'\n')
    print('EXACT BINARY RESULT',f,flush=True);return
 with Path('FMM-A2016-KW25-binary-wide-collisions-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
