"""Small physical candidates from rational-enlarged covers, independent of coverage completeness."""
from pathlib import Path
import collections as co,itertools as it,math,json,time
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
def main():
 t0=time.monotonic()
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 L=json.loads(Path('FMM-A1732-reciprocal-seed-fast-two-plus-peels-result.json').read_text())['peels']
 D=[];N=co.Counter()
 for I,Z,count in sorted(L,key=lambda x:(len(x[0]),x[0])):
    n=len(I)
    if n==0 or n>25:continue
    X,d=compact(tensor([S[i]for i in I]));r,k=commutator(X,d,n);H=[]
    if r<n:
       for a in sorted(range(3),key=lambda j:d[j]):
          for q in (1,2,3,4):
             if q>=d[a] or math.comb(d[a],q)*d[(a+1)%3]>1200:continue
             z,p=koszul(X,d,a,q);H.append([a,q,z,p]);r=max(r,z)
             if r>=n:break
          if r>=n:break
    N[n,r]+=1
    if r<n:D.append(dict(I=I,n=n,lower=r,shape=d,source=Z,comm=k,koszul=H))
 print('counts',dict(N),'seconds',round(time.monotonic()-t0,1),flush=True)
 for W in D:
    if W['n']<=18:print('open',W['I'],'shape',W['shape'],'gap',W['n']-W['lower'],flush=True)
 with Path('FMM-A1743-saturated-two-plus-small-physical-core-screen-result.json').open('x')as file:json.dump(dict(open=D,counts=[[list(k),v]for k,v in N.items()]),file,indent=2)
if __name__=='__main__':main()
