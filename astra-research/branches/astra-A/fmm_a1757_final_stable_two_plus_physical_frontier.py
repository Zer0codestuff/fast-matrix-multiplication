"""Peel literal cores of the independently certified final rational supersets."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1319_one_plus_closure_rank_peeling import close
def file(x):return json.loads(Path(x).read_text())
def main():
 t0=time.monotonic();_,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=file('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json')[0]['packet']
 C=file('FMM-A1744-final-two-plus-rational-saturation-replay-result.json')['saturated']
 U=co.defaultdict(list);N=co.Counter()
 for I,k,_ in C:
    n=sum(len(P[i])for i in I)
    if n>46:N[n]+=1;continue
    V,W=close(S,[P[j]for j in I])
    X=tuple(sorted(it.chain.from_iterable(W)));U[X].append(dict(packet=I,steps=V,n=n))
 Y=[[I,A[0],len(A)]for I,A in sorted(U.items(),key=lambda z:(len(z[0]),z[0]))]
 print('literal residual sizes',dict(co.Counter(map(len,U))),'big omitted',sum(N.values()),'sec',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1757-final-stable-two-plus-physical-frontier-result.json').open('x')as f:json.dump(dict(peels=Y,larger=N),f,indent=2)
 known={}
 for key in ('FMM-A1733-reciprocal-one-plus-exact-rank-replay-result.json',):
    for h in file(key)['small']:known[tuple(h['Z'])]=len(h['Z'])
 for key in ('FMM-A1728-reciprocal14-exact-strassen-tail-replay-result.json',):
    for h in file(key)['physical']:known[tuple(h['indices'])]=len(h['indices'])
 for key,idx in (
   ('FMM-A1741-independent-six-completion-minor-certificates-result.json','I'),
   ('FMM-A1752-independent-small-core-affine-minor-replay-result.json','I'),
   ('FMM-A1755-independent-13-mixed-pin-quotient-replay-result.json','I')):
    for h in file(key):known[tuple(h[idx])]=len(h[idx])
 R=[];H=co.Counter()
 for I,A,k in Y:
    n=len(I)
    if not n or n>23:continue
    if I in known:H[n,n]+=1;continue
    X,d=compact(tensor([S[i]for i in I]));r,q=commutator(X,d,n);K=[]
    if r<n:
       for h in sorted(range(3),key=lambda j:d[j]):
          for deg in (1,2,3):
             if deg>=d[h]or math.comb(d[h],deg)*d[(h+1)%3]>750:continue
             z,p=koszul(X,d,h,deg);r=max(r,z);K.append([h,deg,z,p])
             if r>=n:break
          if r>=n:break
    H[n,r]+=1
    if r<n:R.append(dict(I=I,source=A,n=n,shape=d,lower=r,comm=q,koszul=K))
 print('screen',dict(H),'small open',len(R),'sec',round(time.monotonic()-t0,1),flush=True)
 for g in R[:12]: print('target',g['I'],g['shape'],g['lower'],flush=True)
 with Path('FMM-A1757-final-stable-two-plus-small-screens-result.json').open('x')as f:json.dump(dict(open=R,hist=[[a,b]for a,b in H.items()]),f,indent=2)
if __name__=='__main__':main()
