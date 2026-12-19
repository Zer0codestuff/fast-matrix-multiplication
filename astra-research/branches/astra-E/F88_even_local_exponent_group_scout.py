"""Project-local exact even LITA archive; common-factor restriction ledgers."""
from pathlib import Path
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
import hashlib,time,math,json,sys
from F04_materialize_grouped_outer import even,put
from merge_weighted_pairs_exact import norm
from F84_multileg_convex_group_atlas import choose,bits,e_root
p=Path(__file__).parent

def run(n):
 Q,A=even(n);N=len(A);assert Q==(n,)*3
 if n==32:assert N==14180
 f=p/(f'{n}x{n}x{n}_m{N}_Q_F88-even-stock.txt.gz');rawsha=put(f,Q,N,iter(A));s=time.perf_counter();print(Q,N,rawsha,flush=True)
 G=[defaultdict(list)for h in range(3)]
 for i,(w,U) in enumerate(A):
    for h,V in enumerate(U):
       T,z=norm(V);G[h][T].append((i,z))
 one=[];GG=[];data=[];K=[]
 for h,X in enumerate(G):
    H=Counter(map(len,X.values()));print(h,H,flush=True);one.append(dict(mode=h,hist=H,pressure_root_3t=e_root(H,n**3)))
    for i,(V,L) in enumerate(X.items()):
       if len(L)>1:
          t=sum(1<<j for j,z in L);GG.append((t,h));K.append(dict(ids=[j for j,z in L],scales=[str(z)for j,z in L],mode=h));data.append((V,L))
 t=math.log(N)/math.log(n**3);score,Z,big,states,c=choose(GG,t);J=[(h,list(bits(k)))for h,k in Z];H=Counter(len(L)for j,L in J);H[1]=N-sum(len(L)for j,L in J);res=dict(shape=Q,actual_base=N,pure_square_exponent=math.log(N)/math.log(n),single_mode=one,multimode=dict(hist=H,pressure_root_3t=e_root(H,n**3),class_intersection_max_component=c,trees=states,heuristic_components=big,groups=J),rawsha=rawsha,source=f.name,all_nonsingleton_projective_classes=K,seconds=time.perf_counter()-s);(p/f'F88-LITA-{n}-EXACT-COMMON-FACTOR-RESTRICTIONS.json').write_text(json.dumps(res,indent=2)+'\n');print({k:v if k!='multimode'else{a:b for a,b in v.items()if a!='groups'}for k,v in res.items()if k!='all_nonsingleton_projective_classes'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
