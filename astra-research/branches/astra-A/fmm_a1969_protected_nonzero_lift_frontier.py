"""A1968: coupled zero/native masks and actual Segre lift ideals in
the short-nine paired banks (not a global 152 exclusion)."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fractions import Fraction
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1955_four_anchor_quotient_pressure import combine

def columns(A,n=None):
 if not A:return M(n or 0,0)
 return M([list(x)for x in zip(*A)])
def feasible(U,K,F,H,required):
 # Physical H is a concatenated disjoint basis in the old component,
 # using separately each group coordinate. U_i is a pair of permitted groups.
 Z=[combine(F,q)for q in K]
 coords=[coordinate_target(sum(H,[]),z)for z in Z]
 assert all(z is not None for z in coords)
 d=[len(L)for L in H]
 unknown={j:False for j in required}
 for g in (0,1):
  active=[i for i,u in enumerate(U)if g in u]
  A=columns([[Q(str(q.get(i,0)))for q in K]for i,u in enumerate(U)if g in u],len(K))
  R=columns([[Q(str(z.get(j,0)))for z in coords]for j in range(sum(d[:g]),sum(d[:g+1]))],len(K))
  N=M([[A[i,j]if j<A.ncols()else R[i,j-A.ncols()]for j in range(A.ncols()+R.ncols())]for i in range(len(K))])
  if N.rank()>A.rank():return False
  for i in required:
   if i not in active:continue
   j=active.index(i)
   selector=[Q(t==j)for t in range(A.ncols())]
   J0=M([[A[r,t]for t in range(A.ncols())]for r in range(A.nrows())]+[selector])
   if J0.rank()>A.rank():
    unknown[i]=True
   else:
    # If e_j lies in row(A), e_j u is forced by the right side.
    # Row (e_j | 0) belongs to row(A|R) iff it forces only zeros.
    J1=M([[N[r,t]for t in range(N.ncols())]for r in range(N.nrows())]+[selector+[Q(0)]*R.ncols()])
    if J1.rank()>N.rank():unknown[i]=True
 return all(unknown.values())

def bank(S,G,src,c,w):
 a,b=(c+1)%3,(c+2)%3
 N=[[decode(v)for v in f]for f in src['terms']]
 def subspace(F,h):return list(pivots(S[i][h]for i in F).values())
 soft=next(j for j in range(2)if sum(not residue(x[a],pivots(subspace(G[j],a)))and not residue(x[b],pivots(subspace(G[j],b)))for x in N)==4)
 H=[subspace(G[soft],h)for h in (a,b)]
 F=[x for x in N if not residue(x[a],pivots(H[0]))and not residue(x[b],pivots(H[1]))];assert len(F)==4
 def dyad(u,v):
  i,j=coordinate_target(H[0],u),coordinate_target(H[1],v);assert i is not None and j is not None
  return sp.Matrix(len(H[0]),len(H[1]),lambda s,t:sp.Rational(i.get(s,0))*sp.Rational(j.get(t,0)))
 P=[dyad(x[a],x[b])for x in F]
 r=next(i for i,v in w.items()if v);z=sp.zeros(*P[0].shape)
 for i in G[soft]:
  z+=dyad(S[i][a],S[i][b])*sp.Rational(S[i][c].get(r,0)/w[r])
 L=[sp.Matrix(list(t))for t in P];assert sp.Matrix.hstack(*L,sp.Matrix(list(z))).rank()==5
 v=sp.symbols('v:4');Y=z+sum((x*M for x,M in zip(v,P)),sp.zeros(*z.shape))
 eq=[l for I,J in it.product(it.combinations(range(Y.rows),2),it.combinations(range(Y.cols),2))if(l:=sp.expand(Y.extract(I,J).det()))]
 g=sp.groebner(eq,*v)
 sols=sp.solve(list(g),v,dict=True)
 return dict(soft=soft,Z=[[str(x)for x in row]for row in z.tolist()],dyads=[[[str(x)for x in row]for row in M.tolist()]for M in P],lift_ideal=list(map(str,g)),candidate_solutions=[{str(k):str(v)for k,v in s.items()}for s in sols])

def main():
 S,I,E,V=frame()
 hits=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in hits[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 G=[[list(pivots(S[i][h]for i in J).values())for J in grp]for h in range(3)]
 Z=json.load(open('FMM-A1966-four-anchor-single-lost-rigidity-result.json'))
 T={(tuple(m['E']),m['cut']):m for m in json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'))}
 out=[];cache={}
 for node in Z['results']:
  if node['certificates']:continue
  J=node['I'];F=[[S[i][h]for i in J]for h in range(3)]
  for o in node['near']:
   if o['rank_source'][0]!='A1951-9-tight'or 'support'not in o:continue
   c=o['C'];k=o['host'];W=o['support']
   a,b=(c+1)%3,(c+2)%3;L=[i for i in range(4)if i not in W]
   K={h:dependencies([residue(u,P[h])for u in F[h]])[1]for h in(a,b)}
   H={h:[G[h][k],sum([G[h][j]for j in range(3)if j!=k],[])]for h in(a,b)}
   Y=[];rule=(((),(0,1)),((0,1),()),((0,),(0,)),((1,),(1,)))
   for mask in it.product(range(len(rule)),repeat=len(L)):
    R={h:[(0,)for i in range(4)]for h in (a,b)}
    for i,m in zip(L,mask):
     R[a][i],R[b][i]=rule[m]
    if all(feasible(R[h],K[h],F[h],H[h],W)for h in (a,b)):Y.append(mask)
   key=(tuple(o['rank_source'][1]),c)
   if key not in cache:cache[key]=bank(S,[hits[k],hits[k+3]],T[key],c,decode(o['w']))
   print(J,'axis',c,'protected',W,'masks',Y,'bank',cache[key]['lift_ideal'],flush=True)
   out.append(dict(I=J,axis=c,host=k,protected=W,masks=Y,bank=cache[key]))
 with Path('FMM-A1969-protected-nonzero-lift-frontier-result.json').open('x')as file:json.dump(out,file,indent=2)
if __name__=='__main__':main()
