"""Audit final saturation of the 5312 physical supersets, even after their last enlargement."""
from pathlib import Path
import collections as co,itertools as it,time,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1730_reciprocal_seed_two_plus_exact_frontier import mod3,m3span,row_reduce,norm
def rq(V,X,J):
 U=[]
 for y in V:
    z=y.copy()
    for i,w in zip(J,X):
       if z[i]:
          a=z[i]
          z=[x-a*t for x,t in zip(z,w)]
    U.append(z)
 return M(U).rank()
def main():
 t0=time.monotonic()
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 K=json.loads(Path('FMM-A1732-reciprocal-seed-fast-two-plus-covers-result.json').read_text())['closures']
 N=len(P)
 R=[[list(pivots(S[i][h]for i in L).values())for h in range(3)]for L in P]
 A=[[[bit(z)for z in U]for U in V]for V in R]
 B=[[[mod3(z)for z in U]for U in V]for V in R]
 C=[[[[Q(str(v.get(j,0)))for j in range(36)]for v in U]for U in V]for V in R]
 d=[[len(U)for U in V]for V in C]
 cnt=co.Counter();F=co.defaultdict(list);Memo={}
 def verify(L):
    J=set(L);steps=[]
    while True:
       key=tuple(sorted(J))
       if key in Memo:return Memo[key],steps
       X=[M(list(it.chain.from_iterable(C[i][h]for i in key))).rref()for h in range(3)]
       ranks=[r for U,r in X];Q0=[U.tolist()[:r]for U,r in X];P0=[[next(i for i,v in enumerate(w)if v)for w in X]for X in Q0]
       D=[extend({},[x for i in key for x in A[i][h]])for h in range(3)]
       E=[m3span([x for i in key for x in B[i][h]])if len(D[h])!=ranks[h] else None for h in range(3)]
       out=[]
       for j in range(N):
          if j in J:continue
          for h in range(3):
             if len(D[h])==ranks[h]:
                if len(extend(D[h],A[j][h]))==ranks[h]+d[j][h]:continue
             if E[h]is None:E[h]=m3span([x for i in key for x in B[i][h]])
             if len(E[h])==ranks[h]:
                Y=m3span([row_reduce(y,E[h])for y in B[j][h]])
                if len(Y)==d[j][h]:continue
             r=rq(C[j][h],Q0[h],P0[h]);cnt['Q-tests']+=1
             if r<d[j][h]:out.append((j,h));break
       if not out:
          Memo[key]=key;return key,steps
       J.update(j for j,h in out);steps.append(out)
 for i,(I,n,V)in enumerate(K):
    J,T=verify(I);F[J].append([I,n,V,T])
    if T:cnt['extensions']+=1
    if i%500==499:print('audited',i+1,dict(cnt),'seconds',round(time.monotonic()-t0,1),flush=True)
 print('certified',len(F),'statistics',dict(cnt),'seconds',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1744-final-two-plus-rational-saturation-replay-result.json').open('x')as file:json.dump(dict(saturated=[[J,len(V),V[0]]for J,V in F.items()],corrected=[(J,Q)for J,V in F.items()for Q in V if Q[-1]],counts=cnt),file,indent=2)
if __name__=='__main__':main()
