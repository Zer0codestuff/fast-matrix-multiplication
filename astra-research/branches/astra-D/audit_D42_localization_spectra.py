"""Exact inclusion-minimal prime-localization sets per full support profile."""
from pathlib import Path
from functools import lru_cache as memo
from sympy import factorint
import json,sys
from audit_D38_multilevel_outer_flags import nth_intersections,read_atom,E,D0
from audit_D42_smith_flag_lattices import saturated_span,snf,witness

def analyse(T,j,V,emit=True,thresholds=None):
 d=T[0][j].rows
 L,Li,upL=nth_intersections([q[j].T for q in T],d)
 R,Ri,upR=nth_intersections([q[(j-1)%3]for q in T],d)
 Li=list(map(saturated_span,Li));Ri=list(map(saturated_span,Ri))
 @memo(None)
 def invariants(a,b):
    D=snf(Li[a].T*Ri[b],False)
    return tuple(abs(int(n))for n in D.diagonal()if n)
 @memo(None)
 def pairs(r,z):
    return [(a,b,tuple(sorted(factorint(invariants(a,b)[r-1]))))for a,u in enumerate(L)for b,v in enumerate(R)if u|v|z==u|v and min(Li[a].cols,Ri[b].cols)>=r and len(invariants(a,b))>=r]
 def chains(Z):
   S=[((),frozenset())]
   for r,z in zip(thresholds or tuple(range(1,len(Z)+1)),Z,strict=True):
      H=pairs(r,z);P={}
      for s,pr in S:
        for a,b,n in H:
           if s and not (a in upL[s[-1][0]] and b in upR[s[-1][1]]):continue
           Q=pr|frozenset(n);key=(a,b,Q)
           if key not in P:P[key]=(s+((a,b),),Q)
      S=list(P.values())
   A=[]
   for s,pr in sorted(S,key=lambda r:len(r[1])):
      if not any(z<=pr for p,z in A):A.append((s,pr))
   assert A
   return A,len(S)
 O=[]
 for z,(u,g) in enumerate(V):
   W,n=chains(u);C=[]
   for s,P in W:
    rs=thresholds or tuple(range(1,len(u)+1));C0=dict(primes=sorted(P),chain=s,smith_last=[invariants(a,b)[r-1]for r,(a,b)in zip(rs,s,strict=True)])
    if emit:
      H=witness(s,Li,Ri,rs,d,tuple(sorted(P)));Hi=H.inv();R0=[]
      for r in rs:
        a,b=Hi[:r,:],H[:,:r]
        v=sum(1<<k for k,O in enumerate(T)if not any(a*O[j]) or not any(O[(j-1)%3]*b))
        R0.append(v)
      assert list(u)==R0 # u is a maximal Q profile
      C0['gauge']=[[str(v)for v in R]for R in H.tolist()]
    C.append(C0)
   O.append(dict(profile_id=z,masks=u,num_paths=n,minimal_localizations=C))
 return O

def run(ids):
 J=json.loads(Path('audit_D38_multilevel_outer_flags_full_p3_results.json').read_text())
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 C=[]
 from collections import Counter
 for J in J:
   i=J['source_id'];R=J['source']
   if i not in ids:continue
   T=read_atom(R['shape'],D[R['file']])
   for j,d in enumerate(R['shape']):
    if d<3:continue
    V=analyse(T,j,J['complete_flags'][j]);W=Counter(tuple(tuple(S['primes'])for S in v['minimal_localizations'])for v in V)
    C.append(dict(source_id=i,source=R,axis=j,rank=R['rank'],count=len(V),spectrum=[[a,b]for a,b in sorted(W.items())],profiles=V));print(i,j,len(V),W,flush=True)
    Path('audit_D42_localization_spectra_result.json').write_text(json.dumps(C,indent=2)+'\n')
if __name__=='__main__':run(set(map(int,sys.argv[1:])))
