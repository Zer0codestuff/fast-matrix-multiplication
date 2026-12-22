"""Use modular covers ONLY to propose literal subtotals. Test the actual
rational tensors; no coverage/closure assertion from F2 alone."""
from pathlib import Path
import collections as co,itertools as it,json,time,math,sys
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1319_one_plus_closure_rank_peeling import close
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
def roots():
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 W=json.loads(Path('FMM-A1730-reciprocal-seed-two-plus-starts-result.json').read_text())['raw']
 N=len(P)
 A=[[[bit(z)for z in pivots(S[i][h]for i in I).values()]for h in range(3)]for I in P]
 cache={};front={}
 for I,z in W:
    I0=tuple(I);J=I0;trace=[]
    while J not in cache:
       trace.append(J);K=set(J);D=[extend({},[x for i in J for x in A[i][h]])for h in range(3)]
       for j in range(N):
          if j not in K and any(len(extend(D[h],A[j][h]))<len(D[h])+len(A[j][h])for h in range(3)):K.add(j)
       J0=tuple(sorted(K))
       if J0==J:cache[J]=J;break
       J=J0
    K=cache[J]
    for v in trace:cache[v]=K
    if K not in front:front[K]=(I0,z)
 return S,P,front
def main():
 t0=time.monotonic();S,P,front=roots();print('modular candidates',len(front),flush=True)
 O={};N=co.Counter()
 for I in sorted(front,key=lambda i:sum(len(P[j])for j in i)):
    n=sum(len(P[j])for j in I);N[n]+=1
    if n>46:continue
    V,W=close(S,[P[j]for j in I]);J=tuple(sorted(it.chain.from_iterable(W)))
    if J not in O:O[J]=dict(I=I,steps=V,n=n,start=front[I])
 print('distinct core sizes',dict(co.Counter(map(len,O))),'seconds',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1734-two-plus-distinct-constructive-core-catalogue.json').open('x')as file:json.dump(dict(source='FMM-A1725-six-reciprocal-contacts-t1-r153.json',sizes=N,open=[[I,X]for I,X in O.items()]),file,indent=2)
 D=[];R=co.Counter();known={tuple(z['literal']) for z in json.loads(Path('FMM-A1726-reciprocal-seed-one-plus-frontier-result.json').read_text())['peels']}
 for J in sorted(O,key=lambda j:(len(j),j)):
    if not J or J in known:continue
    X,d=compact(tensor([S[i]for i in J]));n=len(J);lb,C=commutator(X,d,n);E=[]
    if lb<n:
       for h in sorted(range(3),key=lambda j:d[j]):
          for deg in (1,2,3):
             if deg>=d[h]or math.comb(d[h],deg)*d[(h+1)%3]>900:continue
             r,k=koszul(X,d,h,deg);lb=max(lb,r);E.append([h,deg,r,k])
             if lb>=n:break
          if lb>=n:break
    R[n,lb]+=1
    if lb<n:D.append(dict(I=J,shape=d,n=n,lb=lb,outer=O[J],comm=C,koszul=E))
 print('new open',len(D),'bounds',dict(R),flush=True)
 for W in D[:20]:print('candidate',W['I'],'shape',W['shape'],'gap',W['n']-W['lb'],flush=True)
 with Path('FMM-A1734-two-plus-distinct-constructive-core-prescreen-result.json').open('x')as file:json.dump(dict(open=D,counts=[[list(k),v]for k,v in R.items()]),file,indent=2)
if __name__=='__main__':main()
