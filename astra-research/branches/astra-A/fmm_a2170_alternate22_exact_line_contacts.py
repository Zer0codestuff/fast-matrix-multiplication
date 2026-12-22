#!/usr/bin/env python3
'''Integrate the alternative 22 chart's single non-flip direction; complete contact set.'''
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import json,math
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic
from fmm_a2160_exact_nonnative17_curve import plus,mul,same,param
from fmm_a1245_portal_jet_rank_cleanup import shorten
from fmm_a1445_exact_finite_flip_breakpoints import roots


def main():
 R=json.load(open('FMM-A2169-alternate22-component-replay-result.json'));K=json.load(open(R['source']));T=[[[Q(v)for v in x]for x in t]for t in zip(*(K[k]for k in 'uvw'))]
 d=R['d'];D=R['nonflip_short'][0];V=[[[Q(0)]*l for l in d]for t in T]
 for (i,h,j),x in zip(R['variables'],D):V[i][h][j]=Q(x)
 assert all(sum(any(x)for x in v)<=1 for v in V)
 N=lambda s:[[plus(a,b,s)for a,b in zip(t,v)]for t,v in zip(T,V)]
 assert exact_tensor(N(Q(1)))==exact_tensor(T)
 X=[];ts=set();C=[]
 for i,j in combinations(range(len(T)),2):
  for h in range(3):
   a,b=T[i][h],V[i][h];c,d0=T[j][h],V[j][h]
   if not any(b)and not any(d0):continue
   R0=[(a[k]*c[l]-a[l]*c[k],a[k]*d0[l]+b[k]*c[l]-a[l]*d0[k]-b[l]*c[k],b[k]*d0[l]-b[l]*d0[k])for k,l in combinations(range(d[h]),2)]
   ts0=roots(R0)
   if ts0 is not None:
    for t in ts0:
     if t and any(plus(a,b,t))and any(plus(c,d0,t)):ts.add(t);X.append([i,j,h,str(t)])
   for w,x in ((a,b),(c,d0)):
    if any(x) and same(w,x):
     i0=next(i for i,v in enumerate(x) if v);A=-w[i0]/x[i0]
     if A:ts.add(A);C.append(str(A))
 print('new exact contacts',X,'zero parameters',C,flush=True)
 O=[];best=22
 for u in sorted(ts|{Q(1),Q(-1),Q(2),Q(-2)}):
    F=N(u);assert exact_tensor(F)==exact_tensor(T);G=shorten([[vec_dic(v)for v in t]for t in F if all(any(v)for v in t)])
    r=len(G);best=min(r,best);print('t',u,'r',r,flush=True);O.append([str(u),r]);
    if r<22 or u in ts:
        Path(f'FMM-A2170-alt22-line-t{u.numerator}d{u.denominator}-r{r}-exact.json').write_text(json.dumps(dict(n=d,m=r,**{k:[[str(t[h].get(j,0))for j in range(d[h])]for t in G]for h,k in enumerate('uvw')}),separators=(',',':'))+'\n')
 Path('FMM-A2170-alternate22-exact-line-contact-result.json').write_text(json.dumps(dict(contacts=X,zeros=C,verified=O,best=best),indent=2)+'\n')
if __name__=='__main__':main()
