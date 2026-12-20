"""Close post-coloop cores by exact modular polynomial rank certificates."""
from collections import defaultdict,Counter
from itertools import product,combinations
from math import comb
from flint import nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F334_orly74_packet_fast_commutator_koszul import cert
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def richer(Z,D,k,pr):
  base=cert(Z,D,k,pr)
  if base:return base
  # Strassen commutator quantitative bound s+rank([X,Y])/2. Also
  # project one dimension to use an invertible slice of largest possible size.
  for a in range(3):
     i,j=[b for b in range(3)if b!=a]
     for s in [min(D[i],D[j])]:
       if 3*s<=2*k-2:continue
       for I in combinations(range(D[i]),s):
         iu={w:l for l,w in enumerate(I)}
         for J in combinations(range(D[j]),s):
           ju={w:l for l,w in enumerate(J)}
           V=[nmod_mat(s,s,pr)for z in range(D[a])]
           for q,w in Z.items():
              if q[i]in iu and q[j]in ju:V[q[a]][iu[q[i]],ju[q[j]]]=w
           mats=[*V,sum(V,nmod_mat(s,s,pr))]+[x+y for n,x in enumerate(V)for y in V[:n]]
           for Q in mats:
             if Q.det():
                W=Q.inv();L=[X*W for X in V]
                if any((X*Y-Y*X).rank()>2*(k-1-s) for n,X in enumerate(L)for Y in L[:n]):return 'projected commutator rank'
  return None
def run(path,orig,packet):
 t0=time.perf_counter();J=json.loads((p/path).read_text());q,T=get(orig)
 assert len(T)==74;pr=251;O=[]
 for R in range(3):
    K=nmod_mat([[rational_mod(x*y,pr)for x,y in product(U[(R+1)%3],U[(R+2)%3])]for U in T],pr)
    assert K.rank()==len(T)
 stats=Counter();pend=[];cache={}
 for S in J['pending']:
    done=False
    for pr in (251,257,263,65521):
      X=[[[rational_mod(x,pr)for x in T[g][j]]for g in S]for j in range(3)]
      I=[pv(nmod_mat(H,pr))for H in X];D=list(map(len,I))
      if len(S) in D:
         other=[u for u in range(3)if D[u]==len(S)][0]
         W=nmod_mat([[X[(other+1)%3][s][i]*X[(other+2)%3][s][j]for i,j in product(range(len(X[(other+1)%3][0])),range(len(X[(other+2)%3][0])))]for s in range(len(S))],pr)
         if W.rank()==len(S):
            stats['full projected flattening']+=1;done=True;break
      L=[ [[(i,X0[g][j])for i,j in enumerate(H)if X0[g][j]]for X0,H in zip(X,I,strict=True)]for g in range(len(S))]
      Y=defaultdict(int)
      for U in L:
        for (i,u),(j,v),(k,w)in product(*U):Y[i,j,k]+=u*v*w
      Z={a:w%pr for a,w in Y.items()if w%pr};key=(tuple(D),tuple(Z.items()),len(S),pr)
      if key not in cache:cache[key]=richer(Z,D,len(S),pr)
      if t:=cache[key]:stats[t]+=1;done=True;break
    if not done:pend.append(S)
 out=dict(source=orig,input=path,k=packet,tabulated=comb(len(T),packet),B_C_mod_defective=J['BC_defective'],all_three_mod_defective=J['ABC_defective'],
     rational_coloop_peeled_to_six=J['peeled_to_at_most_6'],distinct_remaining_cores=len(J['pending']),pending=pend,rank_certificates=stats,seconds=time.perf_counter()-t0,
     scope='Uses all size<=8 modular B circuits, complete superset census, exact rational coloop via 3-prime matrix-rank upper bounds, and exact nonzero minors/commutators/Koszul for remaining cores. Prior F334 closes <=6 packets; no global rank result.')
 (p/f'F374-ORLY74-CIRCUIT-CRT-COMPLETE-{packet}-PACKETS.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
 print({k:v if k!='pending'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
