"""Directed rational flip orbit from genuine reciprocal two-plus realizations.
Targets exact paired-bank rank-drop roots and real cross-packet contacts."""
from pathlib import Path
import collections as co,itertools as it,random,time,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
def sk(W):
 return tuple(m.ray(F)for F in W)
def groups(S,active):
 G=co.defaultdict(list)
 for i,X in enumerate(S):
    for h,W in enumerate(X):G[h,m.ray(W)].append(i)
 return [(h,i,j)for (h,k),L in G.items()for i,j in it.permutations(L,2)if i in active or j in active]
def main():
 t0=time.monotonic();rr=random.Random(1758)
 _,base=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json');target=tensor(base);N=set(map(sk,base))
 fs=sorted(Path('.').glob('FMM-A1731-reciprocal-two-plus-coverage*-r*.json'))
 roots=[]
 for f in fs:
    _,S=read(f);assert tensor(S)==target
    Q0=[i for i,X in enumerate(S)if sk(X)not in N]
    roots.append((S,str(f),[],frozenset(Q0)))
 C=co.Counter();best=153;seen=set();R=[]
 for depth in range(5):
    A=[]
    for S,path,hist,hot in roots:
       if time.monotonic()-t0>93 or best<153:break
       groups0=groups(S,hot);rr.shuffle(groups0);bank=[m.paired(S,h)for h in range(3)]
       for h,i,j in groups0[:25 if depth else 50]:
          if time.monotonic()-t0>93 or best<153:break
          D,gen=find_parameters(S,h,i,j,bank);K=contact_parameters(S,h,i,j);C['tested_pair']+=1
          params=list(set(D)|set(K)|{Q(1),Q(-1)});rr.shuffle(params)
          for u in sorted(params,key=lambda s:(-(s in D),-len(K.get(s,())),max(abs(s.numerator),s.denominator)))[:12]:
             F=flip(S[i],S[j],h,u);Q0=[q for k,q in enumerate(S)if k not in (i,j)]+list(F)
             Q0=[q for q in Q0 if all(q)]
             new=canon(Q0)
             key=factor_key(new)
             if key in seen:continue
             seen.add(key);C['states']+=1
             if u in D or gen or len(new)<len(S):
                new=shorten(new);C['tested_exact_cleanup']+=1
             info=[*hist,dict(h=h,i=i,j=j,t=str(u),contacts=len(K.get(u,())),rank_root=u in D,width=len(new))]
             if len(new)<=153 and (len(new)<len(S)or len(new)<153):
                assert tensor(new)==target and m.brent(new)==36**3
                if len(new)<153:
                   best=len(new)
                   m.dump_tape(f'FMM-A1758-exact-r{best}.json',new,dict(origin=path,steps=info))
                   print('EXACT',best,path,flush=True)
                   break
                C['new_153_endpoints']+=1
                if C['new_153_endpoints']<=6:
                   m.dump_tape(f'FMM-A1758-exact-r153-endpoint{C["new_153_endpoints"]}.json',new,dict(origin=path,steps=info))
             A0=frozenset(i for i,X in enumerate(new)if sk(X)not in N)
             z0=len(groups(new,A0))
             A.append((len(new),-z0,-len(K.get(u,())),len(A0),new,path,info,A0))
          if best<153:break
    print('depth',depth,'states',len(A),'best',best,'stats',dict(C),flush=True)
    if not A or time.monotonic()-t0>93 or best<153:break
    A.sort(key=lambda t:t[:4]);N0=co.Counter();roots=[]
    for _,_,_,_,S,path,hist,hot in A:
       if N0[path]>=3:continue
       N0[path]+=1;roots.append((S,path,hist,hot))
       if len(roots)>=8:break
    R.append(dict(depth=depth,survivors=len(roots),stats=dict(C)))
 with Path('FMM-A1758-reciprocal-global-exact-rankdrop-orbit-result.json').open('x')as file:json.dump(dict(tally=C,best=best,steps=R),file,indent=2)
if __name__=='__main__':main()
