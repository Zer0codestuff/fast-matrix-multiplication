#!/usr/bin/env python3
"""Finite F2 necessary lifting test, jointly using observed A2199 regular quotient marginals."""
from pathlib import Path
from itertools import product,combinations
from random import Random
import argparse,json,math,time
from fmm_a2018_KW25_binary_full_shell import tensor,compact,wedge,slices
from fmm_a1992_KW_rank153_F2_mod4_audit import rank,inds

def quotient(basis,d):
 # Independent elimination rows, deterministic reduced basis.
 P={}
 for a in basis:
    while a:
      z=(a&-a).bit_length()-1
      if z not in P:P[z]=a;break
      a^=P[z]
 def r(a):
    for i,x in sorted(P.items()):
       if a>>i&1:a^=x
    return a
 q=[i for i in range(d)if i not in P]
 return lambda a:sum((r(a)>>i&1)<<j for j,i in enumerate(q))

def idx(A):
 A=list(A);W=[0]
 for x in A:W += [y^x for y in W[:]]
 return {v:i for i,v in enumerate(W)}

def obstructions(W,d,allow,rng,samples):
    V,e=compact(W)
    if max(e)>allow:return ('flat',max(e))
    for k in (3,4,5):
     for h in range(3):
      if e[h]<k:continue
      a,b=(h+1)%3,(h+2)%3
      for p in (1,2):
       C=math.comb(k-1,p)
       if min(math.comb(k,p)*e[a],math.comb(k,p+1)*e[b])<=C*allow:continue
       for j in range(samples):
        P=[rng.randrange(1<<k)for i in range(e[h])]
        if rank(P)<k:continue
        X=set()
        for u in V:X.symmetric_difference_update(tuple(v if i==h else u[i]for i in range(3))for v in inds(P[u[h]]))
        f=list(e);f[h]=k;z=wedge(X,f,h,p)
        if z>allow*C:return ('koszul',h,p,k,tuple(P),z,C)
    return None

def main():
 p=argparse.ArgumentParser();p.add_argument('--tag',default='scan0');p.add_argument('--seconds',type=int,default=125);p.add_argument('--samples',type=int,default=3);a=p.parse_args()
 begin=time.monotonic();rng=Random(2201);T0=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 A0=[tuple(sum((int(v)&1)<<i for i,v in enumerate(x))for x in t)for t in T0['terms']]
 X=[1<<i for i in (0,1,2,10)];Y=[1<<5,1<<9,(1<<7)^(1<<8)]
 aa=[1<<3,1<<5,(1<<6)^(1<<7),1<<9];cc=[1<<4,1<<6,1<<7,1<<10]
 bb=[1<<3,1<<4,1<<5,(1<<7)^(1<<8)];extra=(aa[1],1<<8,cc[3])
 R=json.load(open('FMM-A2200-core17-exact-surplus-masks-result.json'))['masks'];out=[]
 for j,G in enumerate(R):
    if time.monotonic()-begin>a.seconds:break
    e,f=len(G['U']),len(G['W']);B=list(G['blind'])
    xx=X+[aa[i]for i in G['U']];yy=Y+[cc[i]for i in G['W']]
    qu=quotient(xx,12);qw=quotient(yy,12)
    ix=idx(xx);iy=idx(yy)
    A=[(qu(x),y,z)for x,y,z in A0];C=[(x,y,qw(z))for x,y,z in A0]
    D=tensor([(qu(x),y,qw(z))for x,y,z in A0])
    assert D==tensor([(qu(aa[i]),bb[i],qw(cc[i]))for i in B])
    t=[dict(),dict()]
    for h,(K,cap,rep,lif,basis,dims)in enumerate([
      (A,5+f,[(qu(aa[i]),bb[i],cc[i])for i in B],[(qu(aa[i]),bb[i],1)for i in B],iy,(12-len(xx),10,len(yy))),
      (C,7+e,[(aa[i],bb[i],qw(cc[i]))for i in B],[(1,bb[i],qw(cc[i]))for i in B],ix,(len(xx),10,12-len(yy)))]):
       proof=obstructions(tensor(K),(12,10,12),cap+len(B),rng,9)
       if proof:t[h]=dict(known_dyad=True,proof=proof,exhaustive=True,n_pass=0);continue
       def cut(t):return (t[0],t[1],basis[t[2]])if h==0 else (basis[t[0]],t[1],t[2])
       jj=2 if h==0 else 0
       # Recover term slices in the true residual marginal basis. Ambient residual term lists need not individually be contained.
       W=tensor(K+rep);Ws={}
       for u in W:
          v=tuple(0 if k==jj else u[k]for k in range(3));Ws[v]=Ws.get(v,0)^(1<<u[jj])
       assert all(x in basis for x in Ws.values())
       V={tuple(i if k==jj else v[k]for k in range(3))for v,x in Ws.items()for i in inds(basis[x])}
       rs=[1<<k for k in range(len(basis).bit_length()-1)];Ys=[[tensor([(v[0],v[1],z)if h==0 else (z,v[1],v[2])])for z in range(len(basis))]for v in lif]
       total=0;bad=0;kept=0;short=None;timeout=False;q=[]
       for Z in product(range(len(basis)),repeat=len(B)):
          total+=1
          if total%128==0 and time.monotonic()-begin>a.seconds:
             timeout=True;break
          V0=V.copy()
          for ys,z in zip(Ys,Z):V0.symmetric_difference_update(ys[z])
          P=obstructions(V0,dims,cap,rng,a.samples)
          if P:bad+=1;continue
          kept+=1
          if len(q)<12:q.append(Z)
       t[h]=dict(known_dyad=False,tested=total,ruled_out=bad,n_pass=kept,examples=q,exhaustive=not timeout)
    out.append(dict(mask=G,side_L=t[0],side_R=t[1]))
    print(j,G,'states',[(x.get('tested'),x.get('n_pass'),x.get('proof'))for x in t],flush=True)
    Path(f'FMM-A2201-{a.tag}-kernel-masks-lift-result.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':main()
