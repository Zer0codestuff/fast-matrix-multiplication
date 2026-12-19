"""Check which crop cohorts are independent of prior oblique fills."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import sys,json
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace,allow_gamma

def run(n,x):
 J=json.load(open(str(x).removesuffix('.txt.gz')+'-E37-shear-profile.json'));wanted={(g[0],tuple(g[1]),g[2]):(ax,k) for (a,b,_,_,_),js in J for g in js for ax,k in enumerate((a,b)) if (a,b)[ax]};Jall={}
 for (a,b,_,_,_),js in J:
    for g in js:Jall[g[0],tuple(g[1]),g[2]]=[u for u,v in ((0,a),(2,b)) if v]
 d=n//2;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;allow_gamma(U);ctx=U._Coordinates(n);views=tuple(U._View(ctx,(2,3),False) for _ in range(3));P,Q=construct.odd_basis(n)
 L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];Z=Counter();profile=defaultdict(list)
 for X,T in trace(U,d):
    for tag,V in zip(T,X(ctx,views),strict=True):
        if tag not in Jall:continue
        for k in Jall[tag]:
            W=defaultdict(int)
            for i,c in V[k].items():
                a,b=divmod(i,n)
                for (u,p0),(v,q0) in product(L[a],K[b]):W[u*n+v]+=c*p0*q0
            W={i:c for i,c in W.items() if c and (k==2 or i//n!=n-1)}
            lam={i//n:c for i,c in W.items() if i%n==n-1};M={i:c for i,c in W.items() if i%n!=n-1}
            if k==0:good=(all(i//n in (d,d+3) for i in M) and {i%n:c for i,c in M.items() if i//n==d}=={i%n:-c for i,c in M.items() if i//n==d+3})
            else:good=all(i%n==d+3 for i in M)
            Z[k,good,bool(lam)]+=1
            if not good or lam:profile[k,good,bool(lam)].append([tag,lam,M])
 out=dict(d=n//2,groups=[[i,j] for i,j in sorted(Z.items())],exceptional=[[i,j] for i,j in sorted(profile.items())]); print('groups',out['groups'],flush=True)
 (HERE/f'E37-odd-shear-direct-strong-two-prior-fill-dependence-n{n}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]))
