"""Short independent rank>=18 certificate using all exceptional pairs of quotient fibers, not a triangle scan."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,time
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import flat

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());r=len(Z['image_rows']);m,n=[Z['dims'][k] for k in (0,2)];A=basis([int(x,16) for x in Z['image_rows']]);assert len(A)==r==14;D=collections.defaultdict(list);start=time.monotonic()
 for u,v in product(range(1,1<<m),range(1,1<<n)):
    w=flat(u,v,n);D[red(A,w)].append(w)
 O=basis(D[0]);assert len(O)==5;E={};T={}
 for q,V in D.items():
    if not q:continue
    W=[red(O,x) for x in V];D0=basis([x^W[0] for x in W[1:]])
    if D0:E[q]=D0
    T[q]=W
 h=collections.Counter(map(len,E.values()));assert h=={1:184,2:3}
 P=sorted(q for q,J in E.items() if len(J)>=2);assert len(P)==3 and all(q^u in D for q,u in combinations(P,2))
 # A triangular quotient plane has three occupied fibers. Only choices with sum of productive ranks >=3 can exceed 5.
 # Such choices have >=2 productive points because the largest one-fiber extra rank is 2.
 tried=[];seen=set();max_r=0
 for q,u in combinations(sorted(E),2):
    v=q^u
    if v not in D:continue
    f=tuple(sorted((q,u,v)))
    if f in seen:continue
    seen.add(f);
    if sum(len(E.get(w,{})) for w in f)<3:continue
    w=basis([x for k in f for x in T[k]]);assert len(w)<=5
    tried.append(dict(quotient_plane=list(map(hex,f)),projected_lift_rank=len(w)));max_r=max(max_r,len(w))
 # A nontriangular plane has <=2 occupied fibers and can exceed 5 only if both are the three extra-rank-2 points.
 # Every pair of those is triangular. Hence every 2-plane has lift rank <=5 modulo S0.
 # If total rank were <=17, extend its quotient to dim3 with rank-one generators (if needed).
 # The lift has dim17, and modulo S0 choose 12 independent rank-one generators. Since every nonzero point of a
 # binary 3-space lies in 3 of its 7 planes, a plane contains at least ceil(3*12/7)=6 chosen generators, contradiction.
 ans=dict(source=str(a.source),packet=Z['packet'],compact_dims=Z['dims'],S_rank=r,S0_rank=len(O),complete_dyad_count=sum(map(len,D.values())),productive_fiber_ranks=h,top_three_productive_fibers=list(map(hex,P)),top_pair_sums=list(map(hex,(q^u for q,u in combinations(P,2)))),exceptional_triangular_planes=len(tried),max_exact_exceptional_quotient_lift_rank=max_r,all_two_plane_quotient_lift_upper=5,binary_tensor_rank_lower=18,integer_tensor_rank_lower=18,exceptional_plane_replay=tried,scope='Exhaustive in F2 for this 19-slot local packet. Proof uses the 3-space plane incidence 3/7. The integer lower bound follows by reduction, but no Q lower bound is claimed if denominators can be even. Does not bound the full tensor or exclude 18 on this packet.')
 print({k:v for k,v in ans.items() if k not in ('exceptional_plane_replay','scope')},flush=True)
 with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
if __name__=='__main__':main()
