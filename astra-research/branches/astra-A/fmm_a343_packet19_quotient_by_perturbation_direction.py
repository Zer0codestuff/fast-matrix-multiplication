"""Project away a W direction to simultaneously test all rank-one shifts in that direction."""
from pathlib import Path
from itertools import product
import argparse,json,collections
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());P=Z['packet'];U=Z['raw_pivots'];m,r,n=Z['dims'];S=[int(x,16)for x in Z['image_rows']];J=basis([bits(T['w'][i])for i in P]);Q=[]
 for full in [0x80000,0x20,0x1000,0x1020,0x400000000010]:
    assert red(J,full)==0;w=bits([(full>>i)&1 for i in U[2]]);j=next(inds(w));assert w
    def proj(w0):
       if w0>>j&1:w0^=w
       return (w0&((1<<j)-1))|((w0>>(j+1))<<j)
    H=[]
    for X in S:
       y=0
       for i in range(m):y|=proj((X>>(i*n))&((1<<n)-1))<<(i*(n-1));
       H.append(y)
    B=basis(H);D=[]
    for u,v in product(range(1,1<<m),range(1,1<<(n-1))):
       x=flat(u,v,n-1)
       if not red(B,x):D.append(x)
    V=[i for i in P if bits(T['w'][i])==full];rd=len(B);d0=len(basis(D));g=len(P)-len(V)
    e=dict(W_full=hex(full),W_compact=hex(w),old_products_annihilated=V,compact_dims=[m,rd,n-1],projected_rank1_fiber_size=len(D),projected_rank1_span=d0,known_projected_upper=g,projected_image=list(map(hex,B.values())));Q.append(e);print({k:v for k,v in e.items()if k!='projected_image'},flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet=P,certificate=str(a.source),cases=Q,scope='If any projected case has rank >=19, all shifts by x⊗y⊗that W direction retain rank>=19 since the projection annihilates the shift. Projected upper bound below19 rules out use of this shortcut, not the underlying possible lift.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
