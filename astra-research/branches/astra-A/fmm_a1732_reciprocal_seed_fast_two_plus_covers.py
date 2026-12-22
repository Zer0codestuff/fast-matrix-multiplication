"""Fast safe modular overcovers of verified two-plus starts.
Final saturation is certified in Q; differences are retained, not treated as reachability."""
from pathlib import Path
import collections as co,itertools as it,json,time
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1319_one_plus_closure_rank_peeling import close
def main():
 t0=time.monotonic()
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 W=json.loads(Path('FMM-A1730-reciprocal-seed-two-plus-starts-result.json').read_text())['raw']
 N=len(P)
 R=[[list(pivots(S[i][h]for i in I).values())for h in range(3)]for I in P]
 A=[[[bit(z)for z in U]for U in V]for V in R]
 B=[[[[Q(str(v.get(j,0)))for j in range(36)]for v in U]for U in V]for V in R]
 assert all(len(extend({},u))==len(u)for v in A for u in v)
 def test(D,j):
    for h in range(3):
       # This test is intentionally only a mod-2 overreach.
       if len(extend(D[h],A[j][h]))<len(D[h])+len(A[j][h]):return True
    return False
 cache={};front=co.defaultdict(list)
 for I,z in W:
    I0=tuple(I);J=I0;trace=[]
    while J not in cache:
       trace.append(J);K=set(J);D=[extend({},[x for i in J for x in A[i][h]])for h in range(3)]
       for j in range(N):
          if j not in K and test(D,j):K.add(j)
       J0=tuple(sorted(K))
       if J0==J:cache[J]=J;break
       J=J0
    K=cache[J]
    for v in trace:cache[v]=K
    front[K].append((I0,z))
 print('GF2 covers',len(front),'seconds',round(time.monotonic()-t0,1),flush=True)
 O=co.defaultdict(list);counts=co.Counter();notes=co.Counter()
 def cert(I):
    J=set(I)
    while True:
       G=sorted(J);D=[extend({},[x for j in G for x in A[j][h]])for h in range(3)]
       R0=[list(it.chain.from_iterable(B[j][h]for j in G))for h in range(3)]
       r=[M(U).rank()for U in R0]
       if tuple(map(len,D))==tuple(r):notes['rank-safe']+=1;return tuple(G)
       notes['exact-rank-difference']+=1
       for j in range(N):
          if j in J:continue
          if any(M(R0[h]+B[j][h]).rank()<r[h]+len(B[j][h])for h in range(3)):
             J.add(j)
       if len(G)==len(J):return tuple(G)
 for I,z in front.items():
    K=cert(I);O[K].extend(z);counts[len(K),sum(len(P[i])for i in K)]+=len(z)
 print('certified safe supersets',len(O),'rank checks',dict(notes),'seconds',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1732-reciprocal-seed-fast-two-plus-covers-result.json').open('x')as file:
    json.dump(dict(closures=[[I,len(L),L[0]]for I,L in O.items()],counts=[[k,v]for k,v in counts.items()],rank_checks=notes),file,indent=2)
 G=co.defaultdict(list);Z=co.Counter()
 for I in O:
    n=sum(len(P[i])for i in I)
    if n>38:Z[n]+=1;continue
    V,W=close(S,[P[j]for j in I]);J=tuple(sorted(it.chain.from_iterable(W)))
    G[J].append(dict(I=I,steps=V,n=n,starts=len(O[I])))
 print('new core hist',dict(co.Counter(map(len,G))),'oversized',dict(Z),flush=True)
 with Path('FMM-A1732-reciprocal-seed-fast-two-plus-peels-result.json').open('x')as file:
    json.dump(dict(peels=[[J,V[0],len(V)]for J,V in G.items()],large=Z),file,indent=2)
if __name__=='__main__':main()
