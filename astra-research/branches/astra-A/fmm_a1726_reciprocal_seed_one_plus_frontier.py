"""One-plus exact static cover of a new reciprocal 153 seed, then valid peels."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1319_one_plus_closure_rank_peeling import close
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
def main():
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 Q=[[list(pivots(S[i][h]for i in I).values())for h in range(3)]for I in P]
 B=[[[bit(z)for z in U]for U in W]for W in Q]
 r=[[len(extend({},W))for W in V]for V in B]
 bad=co.Counter();D=co.defaultdict(list);N=len(P);H=co.Counter()
 # Store exact ranks of all aggregates, exploiting many repeated closures.
 rc={}
 def er(I,h):
    J=tuple(sorted(I));K=(J,h)
    if K not in rc:rc[K]=len(pivots(v for i in J for v in Q[i][h]))
    return rc[K]
 for ij in it.combinations(range(N),2):
    K=set(ij);A=[extend({},B[ij[0]][h]+B[ij[1]][h])for h in range(3)];Z=[]
    e=[er(K,h)for h in range(3)]
    while True:
       n=len(K)
       for k in range(N):
          if k in K:continue
          for h in range(3):
             # Skip only with exact agreement of both source ranks modulo 2.
             if e[h]==len(A[h])and r[k][h]==len(Q[k][h])and len(extend(A[h],B[k][h]))==e[h]+r[k][h]:continue
             rank=er((*K,k),h)
             if rank==e[h]+len(Q[k][h]):bad['checked_discrepancy']+=1;continue
             assert rank<e[h]+len(Q[k][h]);K.add(k);Z.append([k,h])
             A=[extend(A[i],B[k][i])for i in range(3)]
             e=[er(K,i)for i in range(3)];break
       if len(K)==n:break
    H[len(K),sum(len(P[i])for i in K)]+=1
    if len(K)>2:D[tuple(sorted(K))].append([ij,Z])
 print('closures',dict(H),'nontrivial',len(D),'Q fallback',dict(bad),flush=True)
 O=[];U=co.Counter()
 for I,Z in D.items():
    pairs=[P[i]for i in I];A,B2=close(S,pairs);J=sorted(it.chain.from_iterable(B2));n=len(J)
    if not n:
       U['peel']+=1
       continue
    E=tensor([S[i]for i in J]);W,d=compact(E);bound=max(d);test=[]
    if bound<n:
       r,V=commutator(W,d,n);bound=max(r,bound)
       test.append(V)
    if bound<n:
      for h in sorted(range(3),key=lambda j:d[j]):
       for k in (1,2,3):
         if k>=d[h]or math.comb(d[h],k)*d[(h+1)%3]>1200:continue
         r,p=koszul(W,d,h,k);test.append([h,k,r,p]);bound=max(bound,r)
         if bound>=n:break
       if bound>=n:break
    U[n,bound]+=1
    if bound<n:print('open',J,'from',sum(map(len,pairs)),'shape',d,'lb',bound,flush=True)
    O.append(dict(packets=I,literal=J,peel=A,shape=d,rank_lower=bound,checks=test,starts=len(Z)))
 print('counts',dict(U),flush=True)
 with Path('FMM-A1726-reciprocal-seed-one-plus-frontier-result.json').open('x')as file:json.dump(dict(source='FMM-A1725-six-reciprocal-contacts-t1-r153.json',sizes=[[k,v]for k,v in H.items()],closures=[[k,v]for k,v in D.items()],peels=O,counts=[[k,v]for k,v in U.items()]),file,indent=2)
if __name__=='__main__':main()
