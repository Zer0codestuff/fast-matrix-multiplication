"""Shared 12-dimensional slice kernel; exact rank-one statistics for the last triple's two-shift family."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,time
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,flat

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--branch',choices=(297,302),type=int,required=True);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());K=Z['raw_pivots'];m,r,n=Z['dims'];S=[int(w,16) for w in Z['image_rows']];b=[bits([T['v'][j][k]for k in K[1]])for j in (a.branch,305)];c=[bits([int(k==j) for k in K[2]])for j in (5,19)];assert all(c);assert b[0] and b[1] and b[0]!=b[1]
 t=[((b[0]>>j)&1)|(((b[1]>>j)&1)<<1)for j in range(r)];i,j=next((i,j)for i,j in combinations(range(r),2)if t[i] and t[j] and t[i]!=t[j]);M={0:0,t[i]:S[i],t[j]:S[j],t[i]^t[j]:S[i]^S[j]};R=[s^M[q]for k,(s,q)in enumerate(zip(S,t))if k not in (i,j)];B=basis(R);assert len(B)==r-2
 # Build complete rank-one dictionary in the fixed shared quotient, then each new image picks at most four fibers.
 H=collections.defaultdict(list);start=time.monotonic()
 for u,v in product(range(1,1<<m),range(1,1<<n)):
    w=flat(u,v,n);H[red(B,w)].append(w)
 O=H[0];r0=len(basis(O));Z0=[[red(B,M[1<<g]^flat(k,c[g],n))for k in range(1<<m)]for g in range(2)];Q=[];stats=collections.Counter();R0={}
 for x,y in product(range(1,1<<m),repeat=2):
    z,w=Z0[0][x],Z0[1][y];L=sorted({0,z,w,z^w});rank=r-2+(len(L).bit_length()-1);assert rank in (r-2,r-1,r)
    if tuple(L)in R0:R0[tuple(L)].append([x,y]);continue
    C=[v for q in L for v in H.get(q,[])];d=len(basis(C));stats[rank,d,len(C)]+=1;R0[tuple(L)]=[[x,y]];Q.append(dict(u=x,v=y,underlying_shift_pair=[x,y],S_image_rank=rank,rank1_in_image=len(C),zero_span_rank=d,zero_span_gain=d-r0,centres=list(map(hex,L))))
 for U in Q:
    x,y=U['u'],U['v'];U['reps']=R0[tuple(int(v,16)for v in U['centres'])];
    U['image_rows']=list(map(hex,[q^(flat(x,c[0],n)if t[i]&1 else 0)^(flat(y,c[1],n)if t[i]&2 else 0)for i,q in enumerate(S)]));
 Q.sort(key=lambda t:(t['S_image_rank'],-t['zero_span_rank'],-t['rank1_in_image'],t['u'],t['v']));print(dict(branch=a.branch,unique_shift_images=len(Q),shared_kernel_rank=len(B),shared_S0_rank=r0,profiles={str(k):x for k,x in stats.items()},elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet=Z['packet'],original_rank=19,branch=a.branch,helper305=305,quotient_dyad_count=sum(map(len,H.values())),shared_kernel_image=list(map(hex,R)),shared_kernel_rank=len(B),shared_S0_rank=r0,profiles=[[list(k),v]for k,v in sorted(stats.items())],classes=Q,scope='Necessary double-shift family for rank21 in [297,302,305]+packet, over F2. Both x,y are nonzero since all seven single-direction families have already been excluded by A352. Images ranked using complete rank-one dictionary in their common dim12 quotient; no sufficiency for the original triple.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
