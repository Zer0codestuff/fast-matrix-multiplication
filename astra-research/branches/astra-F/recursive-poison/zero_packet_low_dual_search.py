#!/usr/bin/env python3
"""Find, or falsify, a sharp CP-four obstruction by enumerating abstract zero packets."""
from itertools import product
from pathlib import Path
import json
from prepare_and_replay import bits
def fac(S,l):
 if S==0:return tuple(1<<i for i in range(l))
 j=S.bit_length()-1
 A=[1<<(i-(i>j)) if i!=j else 0 for i in range(l)]
 A[j]=sum(A[i] for i in bits(S) if i!=j)
 assert min(A)>0
 return tuple(A)
def xor(L):
 x=0
 for u in L:x^=u
 return x
def word(a,b,c,db,dc):
 return sum(c<<(dc*(db*i+j)) for i in bits(a) for j in bits(b))
def search(A,B,C,stop=True):
 da,db,dc=[max(X).bit_length() for X in (A,B,C)]
 def evals(U):
  d=max(U).bit_length()
  return [(u,sum((((u&x).bit_count()%2)<<j) for j,x in enumerate(U)),tuple((u&x).bit_count() for x in U)) for u in range(1,1<<d)]
 X,Y,Z=map(evals,(A,B,C))
 p=len(A);MASK=1<<(da*db*dc)
 tab=[[xor(a[j] for j in bits(v)) for v in range(1<<p)] for a in (A,B,C)]
 T=[];L={};found=None
 for u,uu,uI in X:
  for v,vv,vI in Y:
   if tab[2][uu&vv]:continue
   for w,ww,wI in Z:
    if tab[0][vv&ww] or tab[1][uu&ww]:continue
    scalar=sum(a*b*c for a,b,c in zip(uI,vI,wI));assert not scalar&1
    val=(scalar%4)//2;z=word(u,v,w,db,dc)
    j=1<<len(T);T.append((u,v,w,val))
    rr=val
    while z:
     t=z.bit_length()-1
     if t not in L:L[t]=(z,j,rr);break
     y,got,h=L[t];z^=y;j^=got;rr^=h
    else:
     if rr:
      found=[T[i] for i in bits(j)]
      if stop:return found,len(T),len(L)
 return found,len(T),len(L)
def f2shape(A,B,C):
 d=max(A).bit_length(),max(B).bit_length(),max(C).bit_length()
 T=xor(word(a,b,c,d[1],d[2]) for a,b,c in zip(A,B,C))
 D=[]
 for k in range(3):
  B0=set();v=[0]*d[k]
  u,w=[i for i in range(3) if i!=k]
  for t in bits(T):
   L=t//(d[1]*d[2]), t//d[2]%d[1],t%d[2]
   v[L[k]]|=1<<(d[w]*L[u]+L[w])
  for x in v:
   while x:
    y=next((z for z in B0 if x.bit_length()==z.bit_length()),None)
    if y is None:B0.add(x);break
    x^=y
  D.append(len(B0))
 return D
if __name__=='__main__':
 R=Counter() if False else {}
 p=4
 masks=[0]+[v for v in range(1<<p) if v.bit_count()>=2]
 best=None;n=0;skips=0;total_points=0
 for S in product(masks,repeat=3):
  if sum(v==0 for v in S)>=2:continue
  A,B,C=[fac(u,p) for u in S]
  if min(f2shape(A,B,C))<3:skips+=1;continue
  n+=1
  H,m,r=search(A,B,C)
  total_points+=m
  if H is not None:
   V={'p':p,'relation_support':S,'dual_masks':[A,B,C],'obstructed_packet':H,'checked_legal_points':m,'span':r,'marginal_ranks':f2shape(A,B,C)}
   print('HIT',V,flush=True)
   if best is None or len(H)<len(best['obstructed_packet']):best=V
 R={'rank_cap':p,'charts_tested':n,'skipped_low_marginals':skips,'legal_points_tested':total_points,'min_packet_hit':best}
 (Path(__file__).parent/'zero_packet_low_dual_search_result.json').write_text(json.dumps(R,indent=2)+'\n')
 print(R)
