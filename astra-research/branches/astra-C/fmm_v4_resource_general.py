"""Exact resource relaxation on V4 models, allowing higher grade-zero rank and inactive free seeds."""
from functools import lru_cache
from itertools import product
from collections import defaultdict
from pathlib import Path
import json
from fmm_v4_responsive_relax import E,savings,V

def min_index(a):return V.index(a)
outf=tuple((min_index(a)+1)%3 for a in (1,2,3))
vecf=tuple((min_index(a),(min_index(a)-1)%3) for a in (1,2,3))

@lru_cache(None)
def options(u,u0,s0,j,a,L):
    r=u+j; f,g=vecf[a]
    FB=list(product(range(max(0,4-r),min(4,L)+1),range(3),range(3),range(3)))
    O=[]
    for T in sorted(FB,key=sum):
        if sum(T)>3*L//2:continue
        h,z1,z2,c=T
        good=[]
        for kf,kl in product(range(u+1),range(j+1)):
            k=kf+kl
            if k<max(0,2-c):continue
            k0=max(0,kf-u+u0)+kl
            for A,B in product(range(int(k0>0),min(4,k)+1),repeat=2):
                # merging the mutually covered projected rank-one terms in the
                # A- and B-spans cannot leave fewer than 7 at grade zero.
                if s0-k0+min(k0,A*B)<7:continue
                if h+r-k+min(k,min(2,z1+k-A)*min(2,z2+k-B))<4:continue
                cap=[u,u,u]
                # in the active set, span of free A columns bounded by A,
                # and the other free columns at most one each.
                cap[f]=min(u,A+u-kf);cap[g]=min(u,B+u-kf)
                cap=tuple(cap)
                if cap in good:continue
                good.append(cap)
        for q in good:
            if any(all(m<=n for m,n in zip(T0,T)) and all(m>=n for m,n in zip(q0,q)) for T0,q0 in O):continue
            O.append((T,q))
    return O

def case(u,u0,s0,j,L):
    O=[options(u,u0,s0,j[a],a,L) for a in range(3)]
    ans=99;examples=[]
    for (r0,q0),(r1,q1),(r2,q2) in product(*O):
        R=r0+r1+r2
        if sum(R)>3*min(L,ans)//2:continue
        cap=tuple(min(q0[i],q1[i],q2[i]) for i in range(3))
        if any(cap[outf[a]]+j[a]+R[4*a]<4 for a in range(3)):continue
        val=sum(R)-savings(R)
        if val<ans:
            ans=val;examples=[(R,cap)]
        elif val==ans and len(examples)<5:examples.append((R,cap))
    return ans,examples,[len(X) for X in O]

if __name__=="__main__":
    result=[]
    for u in (2,3):
      for u0 in range(u+1):
       for s0 in range(7,15):
        k0=s0-u0
        for ell in range(k0+1):
         L=22-4*u-k0-ell
         if L<0:continue
         for j in product(range(ell+1),repeat=3):
          if sum(j)!=ell:continue
          # Resource constraint from the three mixed blocks and all-odd can
          # only increase minimum cost; ignored in this relaxation.
          mincost,examples,sizes=case(u,u0,s0,j,L)
          row=dict(u=u,u0=u0,s0=s0,j=j,L=L,mincost=mincost,sizes=sizes,examples=examples)
          result.append(row)
    Path('C-FMM-57-v4-resource-general-result.json').write_text(json.dumps(result,indent=2))
    print("total",len(result))
    for k in sorted({(x['u'],x['u0'],x['s0']) for x in result}):
        rows=[x for x in result if (x['u'],x['u0'],x['s0'])==k]
        qualifies=[x for x in rows if x['mincost']<=x['L']]
        if qualifies:print(k,'alive',len(qualifies),'configs',[(x['j'],x['L'],x['mincost']) for x in qualifies])
