"""Complete rational rank/pair-replacement candidate points for a certified 3-leg arc."""
from collections import Counter
from itertools import product,combinations
from flint import fmpq,fmpq_poly,fmpq_mat
from F353_orly74_nonlinear_arc_all_rational_endpoints import det,primitive
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F395_orly74_pure_C_collision_finite_part_regroup import regroup
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def polys(U):return [dict(U).get(i,'0')for i in range(max((j for j,w in U),default=-1)+1)]
def run(path):
 t0=time.perf_counter();J=json.loads((p/path).read_text());q,T=get(J['source']);n=len(T);D=[len(U)for U in T[0]]
 if 'arcs' not in J:raise ValueError('F368 source needed')
 a,b,c=D
 # k = free leg; rows are (k+1,k+2). Rotation preserves trace convention.
 goal=[];ix=[]
 for k in range(3):
    i=(k+1)%3;j=(k+2)%3
    P=fmpq_mat([[U[i][u]*U[j][v]for U in T]for u,v in product(range(D[i]),range(D[j]))])
    I=ys(P.transpose());assert len(I)==n
    goal.append(P*fmpq_mat([U[k]for U in T]));ix.append(I)
 result=[];dest=p/(path.replace('F443-','F452-',1).replace('.json','-ENDPOINTS.json'))
 done=set()
 if dest.exists():
    result=json.loads(dest.read_text())['records'];done={tuple(sorted(R['direction'].items()))for R in result}
 for source in J['arcs']:
    if not source.get('exact'):continue
    tag=source['direction']
    if tuple(sorted(tag.items()))in done:continue
    den=fmpq_poly(list(map(fmpq,source['denominator'])))
    W=[];common={}
    for L in source['numerators']:
       key=tuple(tuple(w)for w in L)
       if key not in common:common[key]=fmpq_poly(list(map(fmpq,polys(L))))
       W.append(common[key])
    V=[];h=0;roots=Counter({u:1 for u,e in den.roots()})
    for d in D:
       B=[W[h+g*d:h+(g+1)*d]for g in range(n)];h+=n*d
       for Q in B:
          g=fmpq_poly()
          for u in Q:
             if u:g=g.gcd(u)if g else u
             if g and g.degree()==0:break
          assert g
          for z,e in g.roots():roots[z]+=1
       V.append(list(map(primitive,B)))
    assert h==len(W)
    minors=[]
    for k in range(3):
      i=(k+1)%3;j=(k+2)%3
      M=[[V[i][g][u]*V[j][g][v]for g in range(n)]for t in ix[k]for u,v in [divmod(t,D[j])]]
      Z=det(M);assert Z and Z(0)
      for s in [0,1,-1]:assert Z(s)==fmpq_mat([[z(s)for z in R]for R in M]).det()
      for z,e in Z.roots():roots[z]+=1
      minors.append([str(w)for w in Z.coeffs()])
    for k,d in enumerate(D):
       for A,B in combinations(V[k],2):
          f=fmpq_poly()
          for i,j in combinations(range(d),2):
             u=A[i]*B[j]-A[j]*B[i]
             if u:f=f.gcd(u)if f else u
             if f and f.degree()==0:break
          if f:
             for z,e in f.roots():roots[z]+=1
    print(tag,'three minor degrees',[len(u)-1 for u in minors],'candidate count',len(roots)+1,'seconds',time.perf_counter()-t0,flush=True)
    tested=[];best=n;archives=[]
    for s in [*sorted(set(roots)|{fmpq(0),fmpq(1),fmpq(-1)}),None]:
       L=[ [[u(s)for u in U]if s is not None else [u[max(v.degree()for v in U)]for u in U]for U in R]for R in V]
       rec=[str(s)];rr=[]
       for k in range(3):
          i=(k+1)%3;j=(k+2)%3
          P=fmpq_mat([[L[i][g][u]*L[j][g][v]for g in range(n)]for u,v in product(range(D[i]),range(D[j]))]);G=ys(P)
          H=cols(P,G);I=ys(H.transpose());Y=rows(H,I).inv()*rows(goal[k],I)
          if H*Y!=goal[k]:rr.append([None,len(G)]);continue
          w=[]
          for g,z in zip(G,Y.tolist(),strict=True):
              R=[L[i][g]for i in range(3)];R[k]=z;w.append(R)
          Y0,stats=merge(w);X=min((regroup(Y0,pi,True)for pi in ((0,1,2),(2,0,1),(2,1,0),(1,0,2))),key=len);r=len(X);rr.append([r,len(G)])
          if r<best:
             best=r
             name=f'2x6x8_m{r}_Q_F452-full-arc-endpoint-{len(result)}-{len(archives)}.txt.gz'
             sha=put_exact(q,X,name);archives.append([name,sha,str(s),k]);print('FOUND',archives[-1],time.perf_counter()-t0,flush=True)
       tested.append(rec+rr)
    result.append(dict(direction=tag,minor_polynomials=minors,all_rational_candidates=tested,best=best,archives=archives))
    dest.write_text(json.dumps(dict(source=path,records=result,seconds=time.perf_counter()-t0,scope='For a certified exact rational arc only. Primitive projective limits for A,B,C; three full dyad minors, all coordinate-zero and pair-proportionality rational roots, and infinity. Exact re-solve each free leg at every candidate. Does not cover changing two legs away from their projective limits.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1])
