"""Finite exact packet subspace rank bounds near the c411 paired and split charts."""
from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from math import comb
from fractions import Fraction
import json,time,sys,subprocess
from flint import fmpq,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
from F175_r45_independent_receiver_atlas import p

def koszul(Y):
   ds=[max(k[i]for k in Y)+1 for i in range(3)];best=max(ds);info=[]
   for j in range(3):
      k,h=[i for i in range(3)if i!=j];d,b,c=[ds[u]for u in (j,k,h)]
      for a in range(1,d):
         dn=list(combinations(range(d),a));up=list(combinations(range(d),a+1));idx={e:i for i,e in enumerate(up)}
         M=nmod_mat(len(up)*c,len(dn)*b,251)
         for z,w in Y.items():
             w=rational_mod(w,251)
             if not w:continue
             x=z[j]
             for m,L in enumerate(dn):
                 if x in L:continue
                 u=idx[tuple(sorted((*L,x)))];i=u*c+z[h];q=m*b+z[k]
                 M[i,q]=(int(M[i,q])+(-1)**sum(x>y for y in L)*w)%251
         r=M.rank();n=comb(d-1,a);hi=(r+n-1)//n;best=max(best,hi)
         info.append([j,a,r,n])
   return best,info

def run(k,files):
 tt=time.perf_counter();R=[]
 for f in files:
   q,T=get(f);A,B,C=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);D=[A,B,C];assert n==63
   Z=list(zip(*T,strict=True));A0=[[rational_mod(w,251)for X in U for w in X]for U in Z]
   txt=f'{k} {n} {A} {B} {C}\n'+'\n'.join(' '.join(map(str,U))for U in A0)+'\n'
   C0=json.loads(subprocess.check_output([p/'F293_simultaneous_packet_defects.run'],input=txt,text=True))
   print('modular candidates',f,k,C0['all_defective'],C0['counts'],time.perf_counter()-tt,flush=True)
   stats=Counter();unclosed=[]
   for S in C0['simultaneous_defects']:
      Mat=[fmpq_mat(D[j],len(S),[Z[j][i][k]for k in range(D[j])for i in S])for j in range(3)]
      r=[Y.rank()for Y in Mat]
      if max(r)==k:stats['modular false positives exact full flatten']+=1;continue
      stats['exact factor rank '+str(r)]+=1
      Y=[(q,ys(q.transpose()))for q in Mat];V=[rows(q,r).transpose().tolist()for q,r in Y]
      F=defaultdict(fmpq)
      for X in zip(*V,strict=True):
         for (a,x),(b,y),(c,z)in product(*[[(i,w)for i,w in enumerate(W)if w]for W in X]):F[a,b,c]+=x*y*z
      F={z:w for z,w in F.items()if w};rank,C1=koszul(F)
      if rank>=k:stats['Koszul closes']+=1
      else:unclosed.append(dict(slots=S,ranks=r,rank_lower=rank,flattenings=C1))
   O=dict(source=f,terms=k,initial_subsets=comb(n,k),modular_candidates=C0['all_defective'],stats=stats,unclosed=unclosed)
   R.append(O);print({a:b if a!='unclosed'else len(b)for a,b in O.items()},time.perf_counter()-tt,flush=True)
   (p/f'F293-C411-EXACT-ALL-{k}-PACKETS.json').write_text(json.dumps(dict(records=R,scope='For original group-fixed ordered summands, every size-k subset tested. Exact factor spans and modular Koszul nonzero minors give scoped rank lower; covers no alternate input scheme and no global rank result.'),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2:])
