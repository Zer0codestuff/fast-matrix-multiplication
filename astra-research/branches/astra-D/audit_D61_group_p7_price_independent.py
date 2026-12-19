"""Price-independent exact Pareto certificate for the p7 balanced cutoff of fixed outer pairs."""
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from sympy import Matrix,eye
import json,sys,time,subprocess
from audit_D57_common_group_threshold_flags import spaces,left,right,annih
from audit_D57_common_group_missing_axis_shear import certificates,Q,A,D,groups,S
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_D42_smith_flag_lattices import saturated_span,units,witness

t=time.time();ATLAS,n=certificates()
def dom(p,q):return p[0]<=q[0] and p[1]>=q[1]
def pareto(U):return {p:x for p,x in U.items()if not any(q!=p and dom(q,p)for q in U)}
def pnum(mask):
 return sum(1<<(j+h*len(groups))for j,g in enumerate(groups)for h,k in enumerate(g)if mask>>k&1)
def case(r):
 U={};allU={};H=[sum(1<<j for j in c)for c in combinations(range(Q[2]),r)]
 for (X,Y),(i,j,q) in ATLAS.items():
  if F(q).denominator!=1:continue
  for z in H:
   m=[bool(x&z and y&z)for x,y in zip(X,Y)];t=Counter(m[a]+m[b]for a,b in groups);u=t[2],t[0];U.setdefault(u,(i,j,str(q),z))
 U=pareto(U);print('r',r,'integral one-shear Pareto',sorted(U),flush=True);allU=dict(U)
 cert=D/f'audit_D61_r{r}_span_checkpoint.json'
 if cert.exists():
  J=json.loads(cert.read_text());L=[(int(m),[tuple(tuple(F(v)for v in row)for row in X)for X in V])for m,V in J['left']];M=[(int(m),[tuple(tuple(F(v)for v in row)for row in X)for X in V])for m,V in J['right']]
 else:
  L0,h=spaces(left(A),7-r);M0,k=spaces(right(A),7-r);L=list(L0.items());M=list(M0.items())
  C0=lambda A:[[m,[[[str(v)for v in row]for row in Z]for Z in L]]for m,L in A];cert.write_text(json.dumps(dict(left=C0(L),right=C0(M)),separators=(',',':'))+'\n')
 print('r',r,'span mask domains',len(L),len(M),flush=True)
 ask=' '.join(map(str,(len(groups),len(L),len(M),len(U),*(pnum(m)for m,X in L),*(pnum(m)for m,Y in M),*(v for a,b in U for v in (a,b)))))+'\n'
 out=subprocess.check_output([str(D/'audit_D61_pair_atlas_pareto_prefilter.run')],input=ask,text=True);picks=[tuple(map(int,l.split()))for l in out.splitlines()];print('strict Pareto candidates',len(picks),flush=True)
 n0=0;n1=0;bad=Counter();news={}
 for a,b,i,j in picks:
  K=a,b
  if any(dom(q,K)for q in allU):continue
  n0+=1;x,Lf=L[i];y,Rf=M[j];seen=False
  for X0,Y0 in product(Lf,Rf):
   X=annih(X0);Y=annih(Y0);P=X.T*Y;rows=tuple(P.T.rref()[1])[:r];n1+=1
   if len(rows)<r:continue
   cols=tuple(P.extract(rows,range(Y.cols)).rref()[1]);assert len(cols)==r;Xa=X.extract(range(7),rows);Ya=Y.extract(range(7),cols)
   Sx,Sy=saturated_span(X),saturated_span(Y);z=units(Sx.T*Sy,())
   if z>=r:G=witness(((0,0),),[Sx],[Sy],(r,),7,());ring='Z'
   else:G=Matrix.hstack(Ya,*Xa.T.nullspace());ring='Q'
   H0=G.inv();T=[]
   for A0,B,C in A:
    B=Matrix(Q[1],7,lambda i,j:B.get((i,j),0))*G;C=H0*Matrix(7,Q[0],lambda i,j:C.get((i,j),0))
    T.append((A0,{(i,j):F(str(B[i,j]))for i,j in product(range(Q[1]),range(7))if B[i,j]},{(i,j):F(str(C[i,j]))for i,j in product(range(7),range(Q[0]))if C[i,j]}))
   q0=sum(1<<k for k,(_,B,C) in enumerate(T)if not any(j<r for i,j in B)or not any(i<r for i,j in C));assert q0|(x|y)==q0
   g=Counter(((q0>>i&1)+(q0>>j&1))for i,j in groups);observ=(g[0],g[2]);assert dom(observ,K)
   V=dict(ring=ring,det=str(G.det()),M=[[str(q)for q in a]for a in G.tolist()],observed_profile=observ,int_pair_units=z,exact_outer_coefficients=exact(T))
   news[observ]=V;allU[observ]=V;seen=True;break
  if not seen:bad[K]+=1
 result=dict(threshold=r,outer_source=S['file'],scope='fixed equal other A axes, shared pair structure, any rational gauge on p7 single cutoff, any monotone 3-price vector',left_masks=len(L),right_masks=len(M),all_mask_pairs=len(L)*len(M),outside_integral_one_shear_candidates=len(picks),strict_candidates_processed=n0,exact_paired_rank_tests=n1,excluded_cost_bins=sorted((k,n)for k,n in bad.items()),integral_one_shear_frontier=sorted(U.items()),exact_Q_full_frontier=sorted(pareto(allU).items()),new_unimodular_or_rational_witnesses=sorted(news.items()));print(result,flush=True)
 return result
if __name__=='__main__':
 J=[]
 for r in map(int,sys.argv[1:]):
  J.append(case(r));(D/'audit_D61_group_p7_price_independent_result.json').write_text(json.dumps(J,indent=2)+'\n')
 print(time.time()-t,flush=True)
