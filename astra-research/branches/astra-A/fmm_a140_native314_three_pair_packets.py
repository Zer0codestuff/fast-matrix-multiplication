"""All nearby packets supporting an old shared-factor pair in each mode."""
from fmm_a139_native314_packet_pencils import *
from fmm_a81_principal_koszul import koszul,direct_rank
from functools import lru_cache
def main():
  import sys
  src,out=map(Path,sys.argv[1:]);sh,T=data(src);U,Q,S=old_terms(T)
  groups=[]
  for k in range(3):
     H=defaultdict(list)
     for i,v in enumerate(U):H[v[k]].append(i)
     groups.append([tuple(x) for G in H.values() for x in combinations(G,2)])
  C=sorted(set(tuple(sorted(set(x+y+z))) for x,y,z in product(*groups)),key=lambda a:(len(a),a))
  print('candidate packets',len(C),flush=True)
  @lru_cache(None)
  def rk(I,k):return rankp([U[j][k] for j in I],65521) if I else 0
  @lru_cache(None)
  def peel(I):
      if len(I)<2:return (),I
      for i in I:
         J=tuple(j for j in I if j!=i)
         X=[k for k in range(3) if rk(I,k)>rk(J,k)]
         if len(X)>=2:
             p,q=peel(J);return ((i,X),)+p,q
      return (),I
  H=Counter();K=Counter();cores={};proof=[];scores=[]
  for I in C:
     P,J=peel(I);H[len(I)]+=1;K[len(J)]+=1
     cores[J]=cores.get(J,0)+1
  R=[];found=None
  for J,num in sorted(cores.items(),key=lambda z:(len(z[0]),z[0])):
      if len(J)<=1:continue
      Y,A=mk_compact(T,J);D=list(map(len,Y))
      F0=[rankp([sum(M,[]) for M in rot(A,k)],65521) for k in range(3)]
      lb=max(F0);evidence=None
      if lb<len(J):
         from math import comb
         for k,m in enumerate(D):
            for q in range(1,m-1):
               P=koszul(A,k,q);d0=comb(m-1,q)
               if min(P.shape)<(len(J)-1)*d0+1:continue
               r=direct_rank(P,65521);b=(r+d0-1)//d0
               if b>lb:lb=b;evidence=(k,q,r,d0)
      E=dict(ids=J,multiplicity=num,compact=D,flattening=F0,lower_bound=lb,evidence=evidence)
      if lb<len(J):
         d,u,h,V=try_packet(T,J);E.update(integer_slice_upper=u,integer_method=h)
         if V is not None:
             found=out.with_name(out.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in J]+V,found)
             R.append(E);break
      R.append(E)
  print('core sizes',dict(K),'unique nontrivial cores',len(R),'remaining',sum(x['multiplicity'] for x in R if x['lower_bound']<len(x['ids'])),flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,rank=len(T),old_mode_pair_counts=list(map(len,groups)),
     candidate_size_counts=H,peeled_core_counts=K,distinct_core_checks=R,full_scheme=str(found) if found else None,
     rank_proof='For at most six original ternary vectors, each nonzero minor has absolute determinant <=6^3 <65521, so mod-p span ranks equal rational ranks for peeling. A term outside others in two modes adds one by simultaneous projection.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
