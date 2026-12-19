"""Orbit compression of the helper-305 substitution classes by exact binary transvections."""
from pathlib import Path
from itertools import product
import argparse,json,collections,time
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import flat
from fmm_a288_independent_binary_pair_fiber_audit import inds

def left(s,phi,m,n):
 return xsum((s>>(i*n))&((1<<n)-1) for i in inds(phi))
def right(s,phi,m,n):
 return sum(((phi&((s>>(i*n))&((1<<n)-1))).bit_count()%2)<<i for i in range(m))
def xsum(x):
 n=0
 for w in x:n^=w
 return n

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['packet_source']).read_bytes());m,r,n=T['dims'];S=[int(w,16) for w in T['image_rows']];w=int(Z['helper_w'],16);v=int(Z['helper_v'],16);i0=next(inds(v));R=[x^(S[i0] if v>>j&1 else 0)for j,x in enumerate(S)if j!=i0];J=basis(R);assert len(J)==13;V=[int(q['quotient_center'],16) for q in Z['classes']];lookup={q:i for i,q in enumerate(V)};W0=[];Q=[]
 p0=list(range(len(V)));find=lambda i: i if p0[i]==i else find(p0[i]);stats=collections.Counter();
 for mode,d in ((0,m),(1,n)):
    for h,phi in product(range(1,1<<d),repeat=2):
       if (h&phi).bit_count()%2:continue
       if mode and ((phi&w).bit_count()%2):continue
       ev=(lambda x:x^flat(h,left(x,phi,m,n),n)) if not mode else (lambda x:x^flat(right(x,phi,m,n),h,n))
       if any(red(J,ev(z)) for z in R):continue
       v0=[lookup.get(red(J,ev(x))) for x in V];stats[f'stabilizers_mode_{mode}']+=1
       ids=[(i,j)for i,j in enumerate(v0)if j is not None and i!=j]
       if not ids:continue
       assert all(j is not None for j in v0) # if an orbit meets affine family, it preserves it here
       stats[f'nontrivial_mode_{mode}']+=1
       for i,j in ids:p0[find(i)]=find(j)
       Q.append(dict(mode=mode,shear_vector=hex(h),covector=hex(phi),crossings=ids))
 D=collections.defaultdict(list)
 for i in range(len(V)):D[find(i)].append(i)
 print(dict(stats=stats,classes=len(D),orbit_size=collections.Counter(map(len,D.values()))),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),transvections=Q,statistics=stats,orbit_representatives=[dict(rep=min(v),orbit=v)for v in sorted(D.values(),key=min)],scope='Exactly verified tensor-action generators preserve S^- and the substitution family. Orbits are under this listed subgroup only, so no assertion full stabilizer discovered.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
