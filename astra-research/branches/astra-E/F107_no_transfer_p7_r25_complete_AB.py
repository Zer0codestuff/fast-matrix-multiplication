"""Matched no-transfer competitors: arbitrary rational A/B gauges/all widths; finite exact C-gauge menu."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict, Counter
from fractions import Fraction as F
from flint import fmpq_mat,fmpq,nmod_mat
import json,sys,time
import numpy as np
from F98_exceptional_receiver_cancel import sha,E
from F40_cross_group_rank_substitution import cols,rows,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent;D=p.parent/'astra-D';prime=65521

def first_nonzero(x):return next(z for z in x if z)
def norm(z):
 c=first_nonzero(z);return tuple(s/c for s in z)
def masks(T,G,ax):
 X=[];Y=[]
 for g in G:
    U=fmpq_mat([r for i in g for r in T[i][ax].transpose().tolist()]);V=fmpq_mat([r for i in g for r in T[i][(ax+2)%3].tolist()]);X.append(U);Y.append(V)
 def rays(M):
    R={norm(Z.entries())for X0 in M for Z in [null(X0)]if Z.ncols()==1};q=[];i=0
    while len(q)<2:
       w=(fmpq(1),fmpq(i));i+=1
       if w not in R:q.append(w)
    return sorted(R)+q
 Z={}
 for a,b in product(rays(X),rays(Y)):
    s=sum(x*y for x,y in zip(a,b,strict=True));
    if not s:continue
    A=fmpq_mat([[x]for x in a]);B=fmpq_mat([[x]for x in b]);m=sum(1<<j for j,(Ux,Vx)in enumerate(zip(X,Y,strict=True))if not any((Ux*A).entries())or not any((Vx*B).entries()));v=null(A.transpose());H=fmpq_mat([x+y for x,y in zip(B.tolist(),v.tolist(),strict=True)]);assert H.det();Z.setdefault(m,sha(H))
 return Z

def table():
 K=[(a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)];return dict(zip(K,map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))

def exact_prof(T,G,W,H,cut):
 Z=H.inv();B=[x[1]*H for x in T];C0=[Z*x[2]for x in T];S=[];r=len(cut)
 for g in G:
    M=fmpq_mat(2*r,2*r)
    for i in g:
        u=cols(B[i],cut).entries();v=rows(C0[i],cut).entries();M+=fmpq_mat([[W[i]*a*b for b in v]for a in u]);
    S.append(M.rank())
 return tuple(S)

def mf(z):return int(z.numerator)*pow(int(z.denominator),-1,prime)%prime

def tape(T,G,W):
 B=[[mf(x)for x in A[1].entries()]for A in T];C0=[[mf(x)for x in A[2].entries()]for A in T];W0=[mf(w)for w in W];return B,C0,W0

def mod_prof(B,C0,W0,G,S):
 r=len(S);R=[]
 for g in G:
    U=[[B[i][k*7+s]for k in range(2)for s in S]for i in g];V=[[C0[i][s*2+k]for s in S for k in range(2)]for i in g];Z=[W0[i]for i in g];M=[[sum(t*U[j][i]*V[j][k]for j,t in enumerate(Z))%prime for k in range(2*r)]for i in range(2*r)];R.append(nmod_mat(M,prime).rank())
 return tuple(R)

def run():
 tt=time.perf_counter();J=json.loads((p/'F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json').read_text())['wins'][49];Q=(2,2,7);File=J['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T=[tuple(C(V.tolist())for V in U)for U in outer_read(Q,S0)];assert check_q(Q,T);W=[first_nonzero(z[0].entries())for z in T];G=J['group_tags'];sz=tuple(map(len,G));assert len(G)==7
 AA=masks(T,G,0);BB=masks(T,G,1);print('full rational AB masks',list(AA),list(BB),flush=True);B0,C0,W0=tape(T,G,W)
 shears=[(i,j,str(s))for i,j in product(range(7),repeat=2)if i!=j for s in (1,-1,2,-2,F(1,2),F(-1,2))];atlas=[None,*shears];book=defaultdict(list);modcount=0
 for z in atlas:
    B=[x[:]for x in B0];V=[x[:]for x in C0]
    if z:
       i,j,g=z;s=mf(fmpq(g));
       for A in B:
          for a in range(2):A[a*7+j]=(A[a*7+j]+s*A[a*7+i])%prime
       for A in V:
          for a in range(2):A[2*i+a]=(A[2*i+a]-s*A[2*j+a])%prime
    for r in range(1,7):
       for C1 in combinations(range(7),r):
          R=mod_prof(B,V,W0,G,C1);modcount+=1
          A=book[r,R];
          if len(A)<40:A.append((z,C1))
 print('C profiles',len(book),'exact-covered finite candidates',modcount,flush=True);P=table();pt=np.zeros((97,97,97),dtype=np.int32)
 for q,v in P.items():
    for z in set(permutations(q)):pt[z]=v
 assert np.min(np.diff(pt[:,1:,1:],axis=2))>=0
 maps=list(book.items());R=[];vol=(92,94,78)
 for W1 in ((vol[0],vol[1],vol[2]),(vol[2],vol[1],vol[0]),(vol[0],vol[2],vol[1])):
    A0,B1,C2=W1;F0=[]
    for ax0,bx0 in product(range(1,A0//2+1),range(1,B1//2+1)):
       for ma,mb in product(AA,BB):F0.append((tuple((ax0 if ma>>j&1 else A0-ax0,bx0 if mb>>j&1 else B1-bx0)for j in range(len(G))),[ax0,bx0,ma,mb]))
    groupAB={h:chart for h,chart in F0};best=[];fixed=[];counter=0
    _G=list(groupAB);V=np.array(_G,dtype=np.intp);U0=V[:,:,0];V0=V[:,:,1];cache={}
    for (r,pr),gaugeProvenance in maps:
       for q in range(1,(C2-1)//7+1):
          if (C2-7*q)%r:continue
          h=(C2-7*q)//r;C3=tuple(q*t+h*rr for t,rr in zip(sz,pr,strict=True));
          if max(C3)>96:continue
          d0=sum(int(pt[A0//2,B1//2,c])for c in C3);fixed.append((d0,r,pr,q,h,gaugeProvenance));
          if C3 not in cache:
             M=pt[U0,V0,np.asarray(C3,dtype=np.intp)].sum(axis=1);k=int(M.argmin());cache[C3]=(int(M[k]),groupAB[_G[k]]);counter+=len(groupAB)
          v,optAB=cache[C3]
          best.append((v,r,pr,q,h,optAB,gaugeProvenance))
    best.sort(key=lambda t:t[0]);fixed.sort(key=lambda t:t[0]);x=best[0][0];res=None
    for v,r,pr,c,h,(av,bv,ma,mb),cand in best:
       if v!=x:break
       for z,Cut in cand:
          H=E(7)
          if z:
             i,j,g=z;H[i,j]=fmpq(g)
          rr=exact_prof(T,G,W,H,list(Cut));
          if rr!=pr:continue
          res=dict(shape=W1,exact=True,rank=v,high_ranks=rr,c_gauge=sha(H),high_cut=Cut,basewidth=c,highthickness=h,axes=[AA[ma],BB[mb]],A_widths=[A0-av,av],B_widths=[B1-bv,bv],leaf_shapes=[(av if ma>>g&1 else A0-av,bv if mb>>g&1 else B1-bv,c*t+h*s)for g,(t,s)in enumerate(zip(sz,rr,strict=True))],all_C_G2_one_shear_checked=modcount,all_AB_prices=counter,fixed_uniform_AB_best=fixed[0][0],scoped_lower_proven_by_mod_rank_and_monotonic_price=True);break
       if res:break
    if res is None:res=dict(shape=W1,lower_only=x,all_AB_prices=counter,fixed_uniform_AB_best=fixed[0][0]);
    R.append(res);print(res,flush=True)
 J=dict(source=File,component_group_sizes=sz,outer_exact=784,matched_AB_axis_mask_choices=[len(AA),len(BB)],one_shear_and_all_cut_modes=modcount,C_profiles=len(book),scope='same full common-A packing and true B/C high contraction without transfer. All rational A/B gauge masks and all two-level widths; coordinate C plus finite elementary shear menu only. Mod p ranks are rigorous lower bounds per candidate; minimum accepted only if an exact Q attainer exists.',cases=R,secs=time.perf_counter()-tt)
 (p/'F107-KAUERS-R25-NO-TRANSFER-STRONGER-MATCHED-CONTROL.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
