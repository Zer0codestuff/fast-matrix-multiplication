#!/usr/bin/env python3
'''Replay the nonnative 17 chart and embed exactly into the full 153 tape.'''
from pathlib import Path
from itertools import product
import json,hashlib
from fractions import Fraction as Q
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2130_independent_lifted_width8_exact import replay
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat,primitive,integer
from flint import fmpz_mat as IM


def exact_tensor(F):
    z={}
    for t in F:
        G=[[(i,v)for i,v in enumerate(x)if v]for x in t]
        for (i,u),(j,v),(k,w) in product(*G):
            c=(i,j,k);s=z.get(c,0)+u*v*w
            if s:z[c]=s
            else:z.pop(c,None)
    return z

def vec_dic(v):return {j:x for j,x in enumerate(v)if x}

def gp(F):
    A=[];seen=set()
    for h in range(3):
        H={}
        for i,t in enumerate(F):
            v=next(x for x in t[h]if x);u=tuple(x/v for x in t[h]);H.setdefault(u,[]).append(i)
        for g in H.values():
            if len(g)>1:A.append(g);seen.update(g)
    X=[]
    for g in A:
        if any(set(g)&p for p in X):raise ValueError('not disjoint')
        X.append(set(g))
    X.extend({x}for x in range(len(F))if x not in seen)
    return [sorted(a)for a in X]

def main():
    J=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));Z=J[-1];assert Z['k']==17
    U=Path('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json');K=json.load(U.open());F=[[[Q(v)for v in r]for r in t]for t in Z['terms']];T=[[[Q(v)for v in r]for r in t]for t in zip(*(K[k]for k in 'uvw'))]
    assert len(T)==len(F)==17 and exact_tensor(F)==exact_tensor(T)
    G=gp(F);C=[[elim([vec_dic(F[i][h])for i in g])[1]for h in range(3)]for g in G]
    cross=[]
    for i,t in enumerate(T):
        if not any(all(not f(vec_dic(v))[0]for f,v in zip(P,t))for P in C):cross.append(i)
    assert cross
    source,A=next(load());assert source==Z['source'];H=[[[int(r.get(j,0))for j in range(36)]for r in v]for i,v in enumerate(A)if i not in set(Z['active'])]
    B=[[{int(i):Q(z)for i,z in D.items()}for D in v]for v in Z['bases']]
    for t in T:
        U0=[]
        for h,x in enumerate(t):U0.append([sum(p*B[h][l].get(j,0)for l,p in enumerate(x))for j in range(36)])
        if not all(v.denominator==1 for u in U0 for v in u):raise ValueError('not integral')
        H.append([list(map(int,u))for u in U0])
    assert len(H)==153 and replay(H)==46656
    fn=Path('FMM-A2158-6square-153-nonnative17-component-INTEGRAL.json')
    with fn.open('x')as file:json.dump(dict(n=[6,6,6],m=153,**{k:[t[h]for t in H]for h,k in enumerate('uvw')}),file,separators=(',',':'))
    P,I=varidx(T);J0,Jcols=jac(T,Z['dims'],I);V,k=J0.nullspace();N=[primitive([int(V[j,i])for j in range(len(I))])for i in range(k)]
    D=flips(T,I,P);Fl=mat([a for *b,a in D],len(I));fr=Fl.rank();assert all(not x for x in (J0*IM(N).transpose()).entries())
    A0=[]
    for v in N:
        if mat([*[x[-1]for x in D],v],len(I)).rank()>fr:A0.append(v)
    A0=sorted(A0,key=lambda v:len({p[0]for p,x in zip(I,v)if x}))
    R=dict(source=source,core=17,dims=Z['dims'],crossing_native_fixed_groups=cross,local_tensor_coefficients=12*10*12,global_coefficients=46656,full_formula=fn.name,sha=hashlib.sha256(fn.read_bytes()).hexdigest(),height=max(abs(v)for t in H for u in t for v in u),jacobian_rank=len(I)-k,tangent=k,flip_tangent=fr,variables=I,nonflip_short=A0[:18]);
    Path('FMM-A2158-nonnative17-component-replay-result.json').write_text(json.dumps(R,separators=(',',':'))+'\n');print({k:v for k,v in R.items() if k not in ('variables','nonflip_short')},flush=True)
if __name__=='__main__':main()
