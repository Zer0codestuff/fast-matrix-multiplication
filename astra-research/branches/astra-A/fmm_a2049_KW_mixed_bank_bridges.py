"""A2049: exact mixed-bank optimization including certified cross-components
and selected low-support new dyads."""
from pathlib import Path
from itertools import product
from collections import Counter
import argparse,subprocess,json,time
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2047_KW_mixed_bank_saturation import bank
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components,tensor
from fmm_a2036_KW_mixed_bank_lazy_circuits import analyze
from fmm_a2028_KW_optimal_free_bank import solve
from fmm_a1992_KW_rank153_F2_mod4_audit import inds

def main():
 P=argparse.ArgumentParser()
 P.add_argument('--seconds',type=int,default=80)
 P.add_argument('--mode',type=int,nargs='+',default=[2,1,0])
 P.add_argument('--limit',type=int,default=16)
 P.add_argument('--output',default='FMM-A2049-KW-mixed-bank-bridges-result.json')
 Q=P.parse_args();A=load();J0=json.load(open('FMM-A2047-KW-mixed-bank-saturation-result.json'));R=[];t0=time.monotonic()
 for h in Q.mode:
  a,b=(h+1)%3,(h+2)%3
  F,D,C=bank(A,h);Z={}
  for o in J0:
   if o['mode']!=h:continue
   for x,y,z,c in o['examples']:
    if o['side']:x,y=y,x
    Z[x,y]=max(Z.get((x,y),0),len(c))
  # Recompute correct bank coordinates even for directions found in
  # reversed charts; column order follows first appearance and is shared.
  p={i:0 for i in C};P0={}
  for i,x in enumerate(D):
   y=1<<i
   while x:
    k=x.bit_length()-1
    if k not in P0:P0[k]=x,y;break
    z,w=P0[k];x^=z;y^=w
  W=[]
  for x,y in Z:
   z=dyad(x,y);w=0
   while z:
    k=z.bit_length()-1
    v,m=P0[k];z^=v;w^=m
   cc=sorted({C[i]for i in inds(w)})
   O=Counter(F[i][h]for i in inds(w));zero=O.pop(0,0)
   q=dict(x=x,y=y,mask=w,touches=cc,net=max(O.values(),default=0)-zero,wt=w.bit_count())
   W.append(q)
  root=components(nullspace(D),F)
  G=sorted(W,key=lambda z:(-len(z['touches']),-z['net'],z['wt'],z['x'],z['y']))
  J=[]
  X=[z for z in G if len(z['touches'])>1]
  J.append(X)
  # Also ask about new columns in the unresolved largest component,
  # selecting by its actual affine gain and keeping dimension bounded.
  k=max(range(len(root)),key=lambda i:len(root[i][1]))
  inner=[z for z in G if z['touches']==[k]]
  for n in range(0,min(24,len(inner)),4):J.append(X+inner[n:n+4])
  for n,z in enumerate(J):
   if not z:continue
   if len(R)>=Q.limit or time.monotonic()-t0>=Q.seconds:break
   S=[t.copy()for t in F]
   for o in z:
    W0=[0]*3;W0[a]=o['x'];W0[b]=o['y'];S.append(W0)
   L0=nullspace([dyad(t[a],t[b])for t in S]);U=components(L0,S)
   W=[];found=False;exact=True
   for I,L in sorted(U,key=lambda x:len(x[1])):
    base=sum(not S[i][h]for i in I)
    if base==len(I):continue
    q=solve(I,L,S,h,limit=25000)
    if q is not None:
     W.append(dict(n=len(I),d=len(L),base=base,profile=[0,len(I)-base,len(I)-q['removed']]))
     if q['removed']>base:found=True;break
     continue
    if len(L)>=32:exact=False;continue
    mask={i:sum((l>>i&1)<<j for j,l in enumerate(L))for i in I}
    H=Counter((mask[i],S[i][h])for i in I)
    ms=max(1000,int(1000*min(22,Q.seconds-(time.monotonic()-t0))))
    raw=(len(H),base+1,5500000,ms,*(v for (k,y),w in H.items()for v in (k,y,w)))
    P0=subprocess.run(['./fmm_a2044_KW_weighted_rank_defect'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
    head,*ans=P0.stdout.splitlines();info=list(map(int,head.split()))
    W.append(dict(n=len(I),d=len(L),base=base,profile=info))
    if info[0]==1:exact=False;break
    if info[0]!=2:continue
    Y=[tuple(map(int,x.split()))for x in ans];M,fail=analyze(Y,list(range(len(Y))));assert not fail
    for i in I:
     x=mask[i];y=S[i][h]
     for j in sorted(M,reverse=True):
      if x>>j&1:a0,b0,_=M[j];x^=a0;y^=b0
     S[i][h]=y
    found=True;break
   R.append(dict(mode=h,chart=n,new=z,blocks=W,exact=exact,found=found));print(dict(mode=h,chart=n,new=len(z),blocks=W,exact=exact,found=found),flush=True)
   if found:
    T=[t for t in S if all(t)];r=len(T)
    assert r<=152 and tensor(T,6,6,6)=={(6*i+j,6*j+k):1<<(6*k+i)for i,j,k in product(range(6),repeat=3)}
    with Path(f'FMM-A2049-KW-mixed-bank-bridges-r{r}-verified-F2.txt').open('x')as file:
     file.write(f'6 6 6 {r}\n')
     for z in T:file.write(' '.join(map(str,z))+'\n')
    print('VERIFIED',r,flush=True);break
  if R and R[-1]['found']:break
 with Path(Q.output).open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
