"""Exact recoefficient and finite-part redistribution on coupled seventh-parameter lines."""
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

def run(bundle,mode):
  J=json.loads(Path(bundle).read_text());q=(3,3,9);R=J['records'][-1];F=R['surfaces'][0];assert len(R['ids'])==7
  fp=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(fp);T=unpack(q,V)
  n=len(T);A,B,C=9,27,27;off=54
  W=[next(x for x in O[0].entries()if x)for O in T];N=[O[0]/v for O,v in zip(T,W,strict=True)]
  G=defaultdict(list)
  for i,V in enumerate(N):G[tuple(V.entries())].append(i)
  Groups=list(G.values());U=fmpq_mat([[N[x[0]].entries()[j] for x in Groups]for j in range(A)])
  Goal=fmpq_mat(A,B*C)
  for a,b,c in product(*map(range,q)):Goal[a*q[1]+b,(b*q[2]+c)*C+c*q[0]+a]=1
  primes=[65521]
  def worst(M):
    p0=primes[0]
    def mod(w):return int(w.numerator)*pow(int(w.denominator),-1,p0)%p0
    return sum(nmod_mat(B,C,[mod(w)for w in P.entries()],p0).rank()for P in M)
  def parse(raw):
     D={}
     for a,w in raw:
        if any(a[j]for j in (1,4,5)):continue # fixed x2,x5,x6 zero in this chart
        j=(a[0],a[2],a[3],a[6]);D[j]=fmpq(w)
     return tuple(sorted(D.items()))
  raw=[parse(L)for L in F['numerators']];den=parse(F['denominator'])
  known=tuple(dict.fromkeys([den,*raw]));a0=(len(known),len(Groups));T0=time.perf_counter();print('unique specialised formal coordinates',a0,flush=True)
  def evaluate(k,t):
     X=defaultdict(fmpq)
     for (i,j,h,z),w in k:X[z]+=w*t[0]**i*t[1]**j*t[2]**h
     return fmpq_poly([X[i]for i in range(max(X,default=-1)+1)])
  stats=Counter();out=[];best=63
  for x,y,z in product(map(fmpq,(-2,0,1,2)),map(fmpq,(-2,0,1,2)),map(fmpq,(-1,0,1)if mode else (0,))):
     t=(x,z,y);L={k:evaluate(k,t)for k in known}
     dd=L[den];assert dd and dd[0]
     D=dd*dd;P0=[L[k]for k in raw];M=[]
     for g in Groups:
        M.append([sum((W[t0]*P0[t0*off+i]*P0[t0*off+B+j]for t0 in g),fmpq_poly())for i,j in product(range(B),range(C))])
     k=max(D.degree(),max(d.degree()for Q in M for d in Q))
     base=[fmpq_mat(B,C,[f[0]/D[0]for f in P])for P in M];assert U*fmpq_mat([A.entries()for A in base])==Goal
     dirs=[];base_rows=[A.entries()for A in base]
     for i in range(1,k+1):
        H=[fmpq_mat(B,C,[f[i]-D[i]*a for f,a in zip(P,A,strict=True)])for P,A in zip(M,base_rows,strict=True)]
        if any(any(A.entries())for A in H):dirs.append((f'coefficient:{i}',H))
     cands=[('ordinary0',base,dirs)]
     for u in [x for x,w in D.roots()]+[None]:
        J0=[[extract(f,D,u)for f in P]for P in M]
        Z0=[fmpq_mat(B,C,[x[0]for x in P])for P in J0];dirs0=[]
        for i in range(1,max(map(len,[Z for P in J0 for Z in P]))):
           H=[fmpq_mat(B,C,[a[i]if i<len(a)else 0 for a in P])for P in J0]
           if any(any(A.entries())for A in H):dirs0.append((f'polar:{i}',H))
        cands.append(('infinity' if u is None else str(u),Z0,dirs0))
     loc=[]
     for name,Q0,D0 in cands:
        assert U*fmpq_mat([A.entries()for A in Q0])==Goal
        assert all(not any((U*fmpq_mat([A.entries()for A in H])).entries())for _,H in D0)
        triples=[({},Q0)]
        for label,H in D0:
           # Complete finite rank-break list along this named pencil plus one generic sample each way.
           R0={fmpq(-1),fmpq(1)}
           for a,b in zip(Q0,H,strict=True):
              _,v=pencil(a,b);R0.update(v)
           for i in sorted(R0):triples.append(({label:str(i)},[a+i*b for a,b in zip(Q0,H,strict=True)]))
        if mode and 1<len(D0)<=3:
           for i,j in combinations(range(len(D0)),2):
              for a,b in product((-1,1),repeat=2):
                 s,H=D0[i];t,U0=D0[j];triples.append(({s:str(a),t:str(b)},[u+a*v+b*w for u,v,w in zip(Q0,H,U0,strict=True)]))
        w0=100;look=None
        for md,P1 in triples:
           stats['searched']+=1
           floor=worst(P1)
           if floor>=best:
              if floor<w0:w0=floor;look=md
              continue
           rank=sum(A.rank()for A in P1)
           if rank<w0:w0=rank;look=md
           if rank<best:
              Q,R0=shape_back(q,P1,Groups,N);assert check_q(Q,unpack(Q,R0));best=rank
              dest=f'3x3x9_m{rank}_Q_F232-coupled-coefficient-recombination.txt.gz';h=put(p/dest,Q,rank,iter(R0));print('physical rank result',best,dest,h,flush=True)
        a=dict(parameter=name,best_lower_bound_in_menu=w0,coefficients=look,residue_axes=[name for name,H in D0],explicit_candidates=len(triples));loc.append(a)
     a=dict(fixed_x1_x3_x4=list(map(str,t)),denominator=[str(w)for w in dd.coeffs()],chart_results=loc);out.append(a)
     (p/'F232-COUPLED-SEVENTH-AXIS-COEFFICIENT-RECOMBINATION.json').write_text(json.dumps(dict(records=out,statistics=stats,best=best,seconds=time.perf_counter()-T0,scope='Exact universal scalar coefficient-functional preserves grouped target. For every fixed secondary coordinate shown, all rational poles and infinity of the seventh parameter and exact rank-breaks in each named single residue/linear coefficient direction, plus optional signed pairs. No global optimum.'),indent=2)+chr(10));print('fixed',t,'menus',len(loc),'best',best,'checked',stats['searched'],'sec',time.perf_counter()-T0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 0)
