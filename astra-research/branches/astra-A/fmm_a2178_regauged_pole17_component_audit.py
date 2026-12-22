#!/usr/bin/env python3
'''Audit genuinely different exact 17-component landings and embed useful ones.'''
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import hashlib,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2150_rational_actual_compact_cores import elim
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic,gp
from fmm_a2130_independent_lifted_width8_exact import replay
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat,primitive
from flint import fmpz_mat as IM

def parse(p):K=json.load(Path(p).open());return [[[Q(x)for x in r]for r in t]for t in zip(*(K[k]for k in 'uvw'))]
def key(F):return set(factor_key([list(map(vec_dic,t))for t in F]))

def main():
 J=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));Z=J[-1];G=[[[Q(v)for v in r]for r in t]for t in Z['terms']];T0=exact_tensor(G)
 A=parse('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json');S0=key(A);S1=key(G);C0=gp(G);C=[[elim([vec_dic(G[i][h])for i in g])[1]for h in range(3)]for g in C0];d=Z['dims'];
 U0=json.load(open('FMM-A2159-nonnative17-atom5-result.json'))['support'];fixed=key([t for i,t in enumerate(A)if i not in U0]);
 src,F=next(load());assert src==Z['source'];H=[[[Q(r.get(j,0))for j in range(36)]for r in t]for i,t in enumerate(F)if i not in set(Z['active'])];B=[[{int(i):Q(z)for i,z in D.items()}for D in v]for v in Z['bases']]
 R=[];Seen=set();done=[]
 paths=sorted(Path('.').glob('FMM-A2177-scan0-landing*-r17-exact-*.json'));print('landings count',len(paths),flush=True)
 for i,p in enumerate(paths):
    T=parse(p);k=key(T);assert len(T)==17 and exact_tensor(T)==T0
    n=tuple(sorted(k));
    if n in Seen:continue
    Seen.add(n);cross=[i for i,t in enumerate(T)if not any(all(not f(vec_dic(v))[0]for f,v in zip(P,t))for P in C)];
    r=dict(path=p.name,native_common=len(k&S1),alt_common=len(k&S0),curve_fixed=len(k&fixed),native_cross=cross);R.append(r);print(r,flush=True)
    if len(done)>=5:continue
    if r['curve_fixed']==len(fixed) or k in (S0,S1):continue
    U=H+[[[sum(x*B[h][l].get(j,0)for l,x in enumerate(v))for j in range(36)]for h,v in enumerate(t)]for t in T];height=max(abs(z)for t in U for v in t for z in v);assert len(U)==153 and replay(U)==46656
    path=f'FMM-A2178-6square-153-pole-rebased{i}-EXACT.json';Path(path).write_text(json.dumps(dict(n=[6,6,6],m=153,**{v:[[int(x)if x.denominator==1 else str(x)for x in t[h]]for t in U]for h,v in enumerate('uvw')}),separators=(',',':'))+'\n')
    P,I=varidx(T);J0,D=jac(T,d,I);V0,n=J0.nullspace();N=[primitive([int(V0[j,i])for j in range(len(I))])for i in range(n)];S=flips(T,I,P);Fl=mat([a for *b,a in S],len(I));fr=Fl.rank();assert all(not x for x in (J0*IM(N).transpose()).entries())
    X=[]
    for z in N:
        if mat([*[x[-1]for x in S],z],len(I)).rank()>fr:X.append(z)
    X.sort(key=lambda v:len({p[0]for p,x in zip(I,v)if x}));w=dict(path=path,source=p.name,sha=hashlib.sha256(Path(path).read_bytes()).hexdigest(),height=str(height),tangent=n,flip_tangent=fr,variables=I,nonflip_short=X[:8]);done.append(w);print({k:v for k,v in w.items()if k not in ('variables','nonflip_short')},flush=True)
 Path('FMM-A2178-regauged-pole17-component-audit-result.json').write_text(json.dumps(dict(cases=R,lifted=done),separators=(',',':'))+'\n')
if __name__=='__main__':main()
