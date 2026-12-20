"""Finite exact directional Laurent extraction through coupled-pole intersections."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,sha,ys
from F222_grouped_laurent_finite_part import extract
from F201_whole_pivot_pencil_transfers import pencil
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(bundle,cap):
  J=json.loads(Path(bundle).read_text());q=(3,3,9);R=J['records'][-1];F=R['surfaces'][0];assert len(R['ids'])==7
  fp=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(fp);T=unpack(q,V)
  n=len(T);A,B,C=9,27,27;off=54
  W=[next(x for x in O[0].entries()if x)for O in T];N=[O[0]/v for O,v in zip(T,W,strict=True)]
  G=defaultdict(list)
  for i,V in enumerate(N):G[tuple(V.entries())].append(i)
  Groups=list(G.values());U=fmpq_mat([[N[x[0]].entries()[j] for x in Groups]for j in range(A)])
  Goal=fmpq_mat(A,B*C)
  for a,b,c in product(*map(range,q)):Goal[a*q[1]+b,(b*q[2]+c)*C+c*q[0]+a]=1
  def worst(M):
    p0=65521
    def mod(w):return int(w.numerator)*pow(int(w.denominator),-1,p0)%p0
    return sum(nmod_mat(B,C,[mod(w)for w in P.entries()],p0).rank()for P in M)
  def parse(raw):
     D={}
     for a,w in raw:
        if any(a[j]for j in (1,2,4,5)):continue # three coupled variables only
        j=(a[0],a[3],a[6]);D[j]=fmpq(w)
     return tuple(sorted(D.items()))
  raw=[parse(L)for L in F['numerators']];den=parse(F['denominator'])
  known=tuple(dict.fromkeys([den,*raw]));tt=time.perf_counter();print('unique formal coordinates on shared corner',len(known),flush=True)
  def evaluate(k,XYZ):
     W=fmpq_poly()
     for (i,j,h),a in k:W+=a*XYZ[0][i]*XYZ[1][j]*XYZ[2][h]
     return W
  # Enumerate intersections of distinct denominator components using x1=a,x4=b,x7=c.
  points=set()
  for a in map(fmpq,(-2,-1,0,1,2)):
     if a!=-1:points.add((a,fmpq(0),-1/(1+a))) # E0=E1=0
     points.add((a,a,fmpq(-1)))                  # x7+1=E1=0
     points.add((a,fmpq(-1),fmpq(0)))            # x4+1=E1=0
  points.update((fmpq(-1),fmpq(-1),z)for z in map(fmpq,(-2,-1,0,1,2)))
  signed=[v for v in product((-1,0,1),repeat=3) if any(v)and next(w for w in v if w)>0]
  # Deterministic interleaving by corner before trying additional slopes.
  fixtures=[(a,b)for b in signed for a in sorted(points)];stats=Counter();out=[];best=63
  for a,b in fixtures:
     XYZ=[]
     for x,y in zip(a,b,strict=True):
        t=fmpq_poly([x,y]);XYZ.append([t**i for i in range(6)])
     L={k:evaluate(k,XYZ)for k in known}
     dd=L[den]
     if not dd or dd[0]:continue
     stats['eligible paths']+=1
     D=dd*dd;P0=[L[k]for k in raw];M=[]
     for g in Groups:
        M.append([extract(sum((W[t0]*P0[t0*off+i]*P0[t0*off+B+j]for t0 in g),fmpq_poly()),D,fmpq(0))for i,j in product(range(B),range(C))])
     r=max(map(len,[Z for P in M for Z in P]));K=[[fmpq_mat(B,C,[a[i]if i<len(a)else 0 for a in P])for P in M]for i in range(r)]
     base=K[0];assert U*fmpq_mat([A.entries()for A in base])==Goal
     O=[(i,Q)for i,Q in enumerate(K[1:],1)if any(any(A.entries()) for A in Q)]
     assert all(not any((U*fmpq_mat([A.entries()for A in H])).entries())for _,H in O)
     cands=[({},base)]
     for label,H in O:
        R0={fmpq(-1),fmpq(1)}
        for U0,V0 in zip(base,H,strict=True):
           _,v=pencil(U0,V0);R0.update(v)
        for i in sorted(R0):cands.append(({label:str(i)},[a+i*b for a,b in zip(base,H,strict=True)]))
     for i,j in combinations(range(len(O)),2):
        l,H=O[i];r,K=O[j]
        for c,d in product((-1,1),repeat=2):cands.append(({l:str(c),r:str(d)},[a+c*b+d*w for a,b,w in zip(base,H,K,strict=True)]))
     low=None;winner=None
     for m,Z in cands:
        stats['linear combinations']+=1
        floor=worst(Z)
        if floor<best:
           P0=Z;v=sum(A.rank()for A in P0)
           if v<best:
              Q,R0=shape_back(q,P0,Groups,N);assert check_q(Q,unpack(Q,R0));best=v
              dest=f'3x3x9_m{v}_Q_F233-boundary-direction.txt.gz';h=put(p/dest,Q,v,iter(R0));print('physical rank result',best,dest,h,flush=True)
        if low is None or floor<low:low=floor;winner=m
     out.append(dict(corner=list(map(str,a)),direction=b,denominator_order=next(i for i,x in enumerate(dd.coeffs())if x),axes=[i for i,R in O],local_modular_floor=low,representative_coefficients=winner,candidates=len(cands)))
     print('corner',list(map(str,a)),b,'axes',len(O),'floor',low,'paths',stats['eligible paths'],'sec',time.perf_counter()-tt,flush=True)
     (p/'F233-BOUNDARY-CORNER-DIRECTIONAL-LAURENT.json').write_text(json.dumps(dict(records=out,stats=stats,best=best,seconds=time.perf_counter()-tt,scope='Finite collection of coupled pole corners and rational transverse slopes. Exact Laurent extraction and single-polar rank breaks, signed paired options. Mod p ranks are valid lower screens; no all-directions statement.'),indent=2)+chr(10))
     if len(out)>=cap:break
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 60)
