"""A1981. Finite Grassmann upper on deaths for arbitrary rational 8->6 restriction.
Saturate every rational support at p before reduction. All six kernels are
allowed to be unrelated, so this also covers nonorthogonal left/right embeddings."""
from pathlib import Path
import collections as co,itertools as it,math,json
from fractions import Fraction as Q
from flint import fmpq as Q0,fmpq_mat as M
from fmm_a1978_D1041_8_to_6_coordinate_frontier import load

def v_p(q,p):
 s=0
 while q.numerator%p==0:q/=p;s+=1
 while q.denominator%p==0:q*=p;s-=1
 return s
def primitive_reduce(D,p):
 # Over Z_(p), choose a smallest-valuation pivot anywhere in remaining
 # rows. Normalizing the pivot row is harmless at the rational subspace
 # level; every elimination coefficient on remaining rows stays integral.
 L=[[Q(x)for x in r]for r in D];K=[]
 while L:
  found=[(v_p(z,p),i,j)for i,u in enumerate(L)for j,z in enumerate(u)if z]
  if not found:break
  _,i,j=min(found);u=L.pop(i);z=u[j];u=[x/z for x in u];K.append(u)
  assert all(q.denominator%p for q in u)
  L=[[x-row[j]*y for x,y in zip(row,u)]for row in L]
 V=[tuple(q.numerator*pow(q.denominator,-1,p)%p for q in u)for u in K]
 if p==2:
  B={0}
  for u in V:
   z=sum(x<<j for j,x in enumerate(u));assert z not in B
   B|={x^z for x in B}
  return frozenset(B)
 else:
  raise NotImplementedError

def norm(D):
 A,r=M(D).rref();return tuple(tuple(str(A[i,j])for j in range(8))for i in range(r))
def features(F,a,col,p):
 C={r:co.Counter()for r in (1,2,4)};raw=co.Counter()
 for T in F:
  A=M([T[a][i:i+8]for i in range(0,64,8)])
  if col:A=A.transpose()
  N=norm(A.tolist());raw[N]+=1
 for N,w in raw.items():
  R=primitive_reduce(N,p);r=len(N)
  assert len(R)==p**r
  C[r][R]+=w
 return C

def upper(P,F,p):
 A=2*sum(w for R,w in F[1].items()if R<=P)
 B=sum(w*int(math.log2(len(P&R)))for R,w in F[2].items()if len(P&R)>1)
 C=sum(w for R,w in F[4].items()if P<=R)
 return [A,B,C]
def main():
 P=Path('../astra-D')
 D=[('D1041',load())]+[(tag,json.loads(P.joinpath(name).read_text())['term_factors'])for tag,name in
     (('D1046','verify-D1046-DPS48-all-ring-336-Eisenstein.json'),('D1047','verify-D1047-DPS48-all-ring-rank336-small-inner-gauges.json'))]
 L=[frozenset((0,a,b,a^b))for a,b in it.combinations(range(1,256),2)if b<a^b]
 assert len(L)==10795 and len(set(L))==len(L)
 R=[]
 for tag,F in D:
  sides=[[(0,True),(2,True)],[(0,False),(1,True)],[(1,False),(2,False)]]
  tab={}
  for a,h in sum(sides,[]):
   K=features(F,a,h,2)
   S=[tuple(upper(p,K,2))for p in L]
   k=max(range(len(L)),key=lambda j:sum(S[j]));m=sum(S[k])
   tab[a,h]=dict(m=m,winner=sorted(L[k]),rank_breakdown=S[k],unique_subspaces=[len(K[r])for r in (1,2,4)],counts=[sum(K[r].values())for r in (1,2,4)],all=S)
  a=[]
  for x,y in sides:
   T=[tuple(r+t for r,t in zip(a,b))for a,b in zip(tab[x]['all'],tab[y]['all'])]
   k=max(range(len(L)),key=lambda j:sum(T[j]))
   a.append(dict(m=sum(T[k]),winner=sorted(L[k]),rank_breakdown=T[k]))
  b=[{k:v for k,v in tab[z].items()if k!='all'}for z in sum(sides,[])]
  lc=336-sum(r['m']for r in a)//2;ls=336-sum(r['m']for r in b)//2
  print(tag,'common',[r['m']for r in a],lc,'independent',[r['m']for r in b],ls,flush=True)
  R.append(dict(tag=tag,common=a,separate=b,min_common=lc,min_separate=ls))
 with Path('FMM-A1981-binary-Grassmann-rational-projection-bound-result.json').open('x')as file:json.dump(dict(number_planes=len(L),result=R),file,indent=2)
if __name__=='__main__':main()
