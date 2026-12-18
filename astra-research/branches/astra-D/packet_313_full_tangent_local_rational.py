"""Padé candidates are only accepted after a complete identity over Q(u)."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import math,json,sys
from audit_F_DPS201_reparam_local_diagonal import K,u,x,zero,one,dot,ff
from audit_F_DPS201_reparam_exact import bm
from packet_313_dirty_nonflip_family import rts,score,sc
from audit_F_DPS201_full_rational_poles import regularize
from audit_F_DPS201_punctured_strassen import rnorm
from verify_tensor import read,check

def po(s):
    return sum((K(q)*u**i for i,q in enumerate(s) if q),zero)
def curve(i):
    H=json.load(open(f'packet_313_full_tangent_local_{i}_formal_result.json'))
    V=H['full_coeff_series'];shape=H['compact_chart_dims'];d=range(len(V[0]))
    F=[];S=Counter()
    for j in d:
        T=[]
        for k,r in enumerate(V[0][j]):
            U=[]
            for l in range(len(r)):
                q=[Q(Z[j][k][l]) for Z in V]
                if H['affine_exact']:
                    a=q if q[-1] else [q[0]];b=[Q(1)]
                else:a,b,c=bm(q)
                U.append(po(a)/po(b));S[len(a)-1,len(b)-1]+=1
            T.append(U)
        F.append(T)
    G=[]
    for a,b,c in product(*(range(d) for d in shape)):
        t=sum((A[a]*B[b]*C[c] for A,B,C in F if A[a] and B[b] and C[c]),zero)
        q=sum((Q(A[a])*Q(B[b])*Q(C[c]) for A,B,C in V[0]),Q(0))
        if t!=K(q):G.append((a,b,c,str(t.as_expr()),str(q)))
    print('degree census',dict(S),'exact identity mismatch',len(G),flush=True)
    if G:
        print(G[:3],flush=True);return
    E=[[[ff(v) for v in r] for r in A] for j,A in H['mode_chart']]
    F=[[[dot(g,v) for g in M] for M,v in zip(E,t)] for t in F]
    coeff=[[(k,{j:v for j,v in enumerate(f) if v}) for k,f in enumerate(t)] for t in F]
    return H,F,coeff,S
def main(i):
    D=curve(i)
    if not D:return
    H,F,CC,S=D
    z0=sc(F,Q(0));initial,_=score(z0);best=initial
    ROOT=set();R=[]
    W=list(set(v for t in F for f in t for v in f if v))
    for v in W:ROOT|=rts(v.denom)
    extra=set()
    for v in W:extra|=rts(v.numer)
    for d in [1,2,3,4,8,9,16,27,64,81]:
        for j in range(-96,97):extra.add(Q(j,d))
    C0=[]
    for t in CC:
        C0.append([(len(F[0][k]),f) for k,f in t])
    poles=[];minimum=[];S0=Counter()
    for q in [None,*sorted(ROOT|extra,key=lambda x:(abs(x),x))]:
        if q is None or q in ROOT:
            X=[regularize(T,q) for T in F]
            A=None if any(v<0 for v,t in X) else [t if not v else [[Q(0) for z in f] for f in t] for v,t in X]
        else:
            c=K.domain.convert(Q(q));W0={v:Q(str(v.numer.evaluate(0,c)/v.denom.evaluate(0,c))) for v in W}
            A=[[[W0[f[r]] if r in f else Q(0) for r in range(n)] for n,f in t] for t in C0]
        if A is None:poles.append('infinity' if q is None else str(q));continue
        s,dd=score(A);S0[s]+=1
        if s[1] and s[0]>=initial[0]:continue
        if s<best:
            best=s
            sol=dict(parameter='infinity' if q is None else str(q),score=s,denoms=dd)
            print('IMPROVED',i,initial,sol,flush=True)
            if not s[1]:
                path=Path(f'FMM-D19-local-{i}-at-{str(q).replace("/","_")}.json')
                ss,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
                all=[]
                for j,t in enumerate(T):
                    if j in H['support']:
                        w,f=rnorm(A[H['support'].index(j)])
                        if w:all.append((w,*f))
                    else:all.append(t)
                out=dict(format='fmm-terms-v1',shape=ss,rank=len(all),layout='trace',ring='Z[1/3]',
                         terms=[dict(weight=str(w),vectors=f) for w,*f in all])
                path.write_text(json.dumps(out,separators=(',',':'))+'\n')
                ss,Z,_,_,sha0=read(path);K0=check(ss,Z,'Z[1/3]',Path.cwd()/'verify_u64.run')
                assert K0['violations']==0
                sol.update(file=path.name,verified=K0,sha=sha0)
            R.append(sol)
        if s<=initial and not s[1]:minimum.append((str(q),s,dd))
    out=dict(sha=H['sha'],global_vector=i,support=H['support'],exact_rational=True,degrees={str(k):v for k,v in S.items()},
             verified_compact_eq=math.prod(H['compact_chart_dims']),baseline=initial,best=best,improvements=R,poles=poles,
             no_worse=minimum,scores={str(k):v for k,v in S0.items()},
             factors=[[[str(v.as_expr()) for v in f] for f in t] for t in F])
    Path(f'packet_313_full_tangent_local_{i}_rational_result.json').write_text(json.dumps(out,indent=2)+'\n')
    print(i,'scout best',best,'no worse coords',[p for p,_,_ in minimum],'poles',poles,flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
