"""Maximal dual projections killing requested native/exterior factor groups."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=10)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--support',type=int,default=5)
p.add_argument('--input',default='FMM-A1015-visible-exterior-branches-offset0.json');p.add_argument('--tag',required=True)
a=p.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open(a.input))
def introw(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));return [int(x*D)for x in v]
def rk(A):
    return flint.nmod_mat((A%101).tolist(),101).rank()
def run(e):
    m=e['profile'];E=D0[tuple(e['helpers'])];ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=np.zeros((n,len(T[0][u]),len(T[0][v])),dtype=np.int64)
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*np.outer(t[u],t[v])
    L0=np.array(L,dtype=np.int64);N=[i for i in range(n)if m[i]];q0=0;proof=None;P0=[]
    EX=[[introw(r)for r in sp.Matrix(z[1]).applyfunc(sp.Rational).T.tolist()]for z in e['external_bases']]
    atoms=sorted(N,key=lambda i:(-m[i],i))
    cases=[(J,K)for k in range(a.support+1)for J in itertools.combinations(atoms,k)
           for s in range(len(EX)+1)for K in itertools.combinations(range(len(EX)),s)]
    # Early test if a native or outside direction is indispensable due to
    # a deficiency in the maximal projection which annihilates it.
    cases.sort(key=lambda t:(sum(m[i]for i in t[0])+len(EX)-len(t[1]),-len(t[1]),t[0],t[1]))
    seen=set()
    for k,(J,B) in enumerate(cases):
        if k%31==0 and time.monotonic()>deadline:break
        LL=[L[i]for i in N if i not in J]+[r for j in B for r in EX[j]]
        X=flint.fmpz_mat(LL);K,r=X.nullspace()
        if not r:continue
        L1=[[int(K[i,j])for i in range(X.ncols())]for j in range(r)]
        # Canonicalize the rational quotient before evaluating.
        A0=sp.Matrix(L1).rref()[0]
        key=tuple(tuple(r)for r in A0.tolist()if any(r))
        if key in seen:continue
        seen.add(key);q0+=1
        Y=np.array([[x%101 for x in b]for b in L1],dtype=np.int64)
        inspan=lambda v: any(sum(x*y for x,y in zip(row,v))for row in L1)
        used=[j for j in J if inspan(L[j])]
        X0=[i for i in range(len(EX))if i not in B and any(inspan(v)for v in EX[i])]
        cap=sum(m[i]for i in used)+len(X0)
        B0=np.einsum('pi,ijk->pjk',Y@L0.T%101,Z,optimize=True)%101
        rank,side=max((rk(np.moveaxis(B0,k,0).reshape(B0.shape[k],-1)),k)for k in range(3))
        if rank>cap:
            proof=dict(projection=L1,used_native=used,used_exterior=X0,rank=rank,axis=side,capacity=cap);break
        if rank==cap and cap>0 and side>0:
            # Cache further saturation candidates for the next exact lift.
            if len(P0)<70:P0.append(dict(projection=L1,used_native=used,used_exterior=X0,rank=rank,axis=side))
    print(e['helpers'],m,e['visible_distribution'],'projections',q0,'tight',len(P0),'proof',proof is not None,flush=True)
    return dict(helpers=e['helpers'],profile=m,visible_distribution=e['visible_distribution'],projections=q0,proof=proof,tight=P0)
out=[]
for e in [z for z in C if z['exclusion']is None][:a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1017-maximal-conditioned-projections-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x['proof']is not None for x in out),flush=True)
