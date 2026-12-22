"""First genuine coupled 23→22 trials; exact positive witness only."""
from pathlib import Path
import itertools as it,time,json,collections as co,random
import numpy as np
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip,plus
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def improve_native(F,limit,seed):
 rng=random.Random(seed);seen=set();C=co.Counter();R=[F];best=len(F);B=F
 support=set(tuple(m.ray(U)for U in V)for V in F)
 for depth in range(6):
    T0=[]
    for S in R:
       if time.monotonic()>limit:break
       G=co.defaultdict(list)
       for k,W in enumerate(S):
          for h,U in enumerate(W):G[h,m.ray(U)].append(k)
       Q0=[(h,i,j)for (h,k),L in G.items()for i,j in it.permutations(L,2)];rng.shuffle(Q0)
       banks=[m.paired(S,h)for h in range(3)]
       for h,i,j in Q0[:28]:
          D,U=find_parameters(S,h,i,j,banks);R0=contact_parameters(S,h,i,j)
          C['pencils']+=1
          params=list(set(D)|set(R0)|{Q(1),Q(-1)});rng.shuffle(params)
          for p in sorted(params,key=lambda a:(-(a in D),-len(R0.get(a,()))))[:5]:
             X,Y=flip(S[i],S[j],h,p)
             A=[X if k==i else Y if k==j else Z for k,Z in enumerate(S)]
             A=shorten([Z for Z in A if all(Z)])
             key=factor_key(A)
             if key in seen:continue
             C['states']+=1;seen.add(key)
             if len(A)<best:
                assert tensor(A)==tensor(F)
                return A,dict(C)
             score=len(R0.get(p,()))
             hot=sum(tuple(m.ray(U)for U in V)not in support for V in A)
             T0.append((len(A),-score,-hot,A))
       if depth>=1 and len(S)==len(F) and rng.random()<.45:
          J=list(it.combinations(range(len(S)),2));rng.shuffle(J)
          for i,j in J[:4]:
             h=rng.randrange(3)
             try:A0=plus(S[i],S[j],h,Q(1),Q(1))
             except AssertionError:continue
             A=canon([Z for k,Z in enumerate(S)if k not in (i,j)]+list(A0));K0=factor_key(A)
             if K0 not in seen:seen.add(K0);T0.append((len(A),-1,0,A));C['plus']+=1
    T0.sort(key=lambda t:t[:3]);R=[x[3]for x in T0[:5]]
    if depth<5 and T0 and any(len(x[3])>len(F)for x in T0):
       s=next(x for x in T0 if len(x[3])>len(F))
       if len(s[3])<=len(F)+1:R.append(s[3])
    if not R or time.monotonic()>limit:break
 return B,dict(C)
def numerical(F,limit,seed):
 T=tensor(F);Y,d=compact(T);P=marginal_pivots(T);r=len(F)-1
 Z=np.zeros(d)
 for i,c in Y.items():Z[i]=float(c)
 V=[np.array([[float(F[q][h].get(i,0))for q in range(len(F))]for i in P[h]])for h in range(3)]
 assert np.linalg.norm(np.einsum('ir,jr,kr->ijk',*V)-Z)<1e-10
 R=[];rr=np.random.default_rng(seed);H=[Z.transpose(h,(h+1)%3,(h+2)%3).reshape(d[h],-1)for h in range(3)]
 best=float('inf')
 for drop in list(range(len(F)))+[rr.integers(len(F))for _ in range(19)]:
    if time.monotonic()>limit:break
    B=[np.delete(X,drop,axis=1)for X in V];noise=rr.choice([0,.01,.05,.1]);B=[X+noise*rr.normal(size=X.shape)for X in B]
    norms=[]
    for k in range(1000):
       for h in range(3):
          a,b=(h+1)%3,(h+2)%3
          Q0=np.einsum('ir,jr->ijr',B[a],B[b]).reshape(d[a]*d[b],r)
          B[h]=np.linalg.lstsq(Q0,H[h].T,rcond=2e-13)[0].T
       if k%10==0 or k==999:
          e=np.linalg.norm(np.einsum('ir,jr,kr->ijk',*B)-Z);norms.append(float(e))
          if e<1e-9 or (len(norms)>22 and abs(e-norms[-15])<1e-12):break
       if k%50==0:
          n=[np.linalg.norm(M,axis=0).clip(1e-90)for M in B];g=(n[0]*n[1]*n[2])**(1.0/3)
          B=[M*(g/v)[None,:]for M,v in zip(B,n)]
    R.append([int(drop),float(noise),norms[-1],k])
    if norms[-1]<best:
       best=norms[-1]
       print('23→22 numeric candidate',best,'drop',drop,flush=True)
    if norms[-1]>1e-7:continue
    for j in range(r):
       for h in (0,1):
          z=B[h][np.argmax(abs(B[h][:,j])),j]
          if z:B[h][:,j]/=z;B[2][:,j]*=z
    bas=[list(pivots(F[q][h]for q in range(len(F))).values())for h in range(3)]
    def lift(U,h):
       K=[{j:X.get(i,0)for j,i in enumerate(P[h])if X.get(i,0)}for X in bas[h]]
       D=coordinate_target(K,U)
       if D is None:return
       W={}
       for j,v in D.items():m.add(W,bas[h][j],v)
       return W
    for k in (8,16,64,256,1024,32768,1000000):
       V0=[[{i:Q(float(v)).limit_denominator(k)for i,v in enumerate(B[h][:,j])if abs(v)>1e-9}for h in range(3)]for j in range(r)]
       if tensor(V0)!=Y:continue
       F0=[[lift(U,h)for h,U in enumerate(W)]for W in V0]
       assert tensor(F0)==T
       return F0,R
 return None,R
def main():
 E=json.loads(Path('FMM-A1814-triple-anchor-localization-result.json').read_text())
 X=[e for e in E if tuple(map(len,e['groups']))==(23,10)]
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 R=[];t0=time.monotonic()
 for j in (0,3):
    A=X[j];I=A['groups'][0];F=[S[i]for i in I]
    W,C=improve_native(F,min(time.monotonic()+14,t0+115),1817+j)
    print(A['E'],'exact after orbit',len(W),C,flush=True)
    V=None;T=[]
    if len(W)==23:
       V,T=numerical(W,min(time.monotonic()+32,t0+115),1817+j)
    else:V=W
    if V is not None:
       W=[F for i,F in enumerate(S)if i not in I]+V
       assert tensor(W)==tensor(S) and m.brent(W)==36**3 and len(W)<=152
       m.dump_tape(f'FMM-A1817-verified-{len(W)}-product-six-square.json',W,dict(anchors=A['E'],replaced=I))
    R.append(dict(E=A['E'],I=I,exact=V is not None,orbit=C,als=T))
    if V is not None or time.monotonic()>t0+115:break
 with Path('FMM-A1817-constructive-triple-anchor-local-rank-search-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
