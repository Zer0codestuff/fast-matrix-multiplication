"""Reduce exceptional helper 305 exactly to 7×14×8 binary affine shifts by substitution."""
from pathlib import Path
from itertools import product
import argparse,json,collections,numpy as np
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def rank1(u,m,n):
 c=0
 for j in range(m):
    z=(u>>(j*n))&((1<<n)-1)
    if c and z and c!=z:return False
    if z:c=z
 return bool(c)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--helper',type=int,default=305);p.add_argument('--w-coordinate',type=int);p.add_argument('--w-mask',type=lambda x:int(x,0));a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());K=Z['raw_pivots'];m,r,n=Z['dims'];S=[int(x,16) for x in Z['image_rows']];assert len(S)==r
 w=bits([(a.w_mask>>i)&1 for i in K[2]]) if a.w_mask is not None else (bits([int(i==a.w_coordinate) for i in K[2]]) if a.w_coordinate is not None else bits([T['w'][a.helper][i] for i in K[2]]));v=bits([T['v'][a.helper][i] for i in K[1]]);h=next(inds(v));S0=[x^(S[h] if v>>j&1 else 0)for j,x in enumerate(S)if j!=h];J=basis(S0);assert len(J)==r-1;Y={};cases=[];c0=collections.Counter();
 D=[0]
 for u in S0:D.extend([u^t for t in D]);
 for u in range(1<<m):
    y=S[h]^flat(u,w,n);z=red(J,y);Y.setdefault(z,[]).append(u)
 for i,(z,L) in enumerate(sorted(Y.items(),key=lambda z:min(z[1]))):
    q=[x^(flat(L[0],w,n) if v>>j&1 else 0)for j,x in enumerate(S)];
    e=0;T0=[]
    for t in D:
       if rank1(t,m,n) and t:T0.append(t)
       if z and rank1(t^z,m,n):T0.append(t^z)
    e=len(basis(T0));rd=len(basis(q));case=dict(cls=i,reps=L,quotient_center=hex(z),image_rank=rd,rank1_in_image=len(T0),zero_span_rank=e,needed_rankmod_zero_for18=18-e,compact_image_rows=list(map(hex,q)));cases.append(case);c0[rd,e]+=1
 print(dict(helper=a.helper,upper_old_dims=Z['dims'],helper_v=hex(v),helper_w=hex(w),same_images=len(Y),shift_stats={str(k):x for k,x in c0.items()}),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet_source=str(a.source),packet=Z['packet'],helper=a.helper,helper_v=hex(v),helper_w=hex(w),shift_classes=len(Y),classes=cases,scope='For a literal helper substitution when no override is given. If the W direction is overridden this is separately a specified shift family; its relation to the two-helper problem uses a second projection. For any F2 decomposition of the 20-slot packet+helper, projecting away one term crossing the old U-span yields T+x⊗v305⊗w305. Conversely any such local rank18 gives a 19-product packet+helper decomposition by adding the adjusted helper. This is an exact F2 equivalence; equal images have equal tensor rank by changing basis in the flattening mode.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
