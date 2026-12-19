"""Exact affine cohorts for the free E35 synthetic C column after E51."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import json,sys,time
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,drops,trace,N,System,E
from compile_E51_arithmetic import reverse_gap_formula,multishear
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply
from E37_odd_deleted_row_fill import tkey
from materialize_E51_synthetic_C import exchange_A
HERE=Path(__file__).resolve().parent

def run(n,K,h=None,variant=None):
    time0=time.monotonic();d=n//2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False);_,proj,_,_=multishear(n,K);old=drops(d,(0,),True)
    tags=[(k,w,h)for f,T in trace(M,d)for k,w,h in T];I={tkey(t):i for i,t in enumerate(tags)};build=lambda p,**kw:build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
    TA0,A0=build(0);TA1,A1=build(0,row_ghost=True);X=reverse_gap_formula(TA0,A0,I,K,d,True)
    if variant:X,swaps=exchange_A(TA0,TA1,A0,A1,I,tags,X,K,d,h,variant)
    ev=transfer(TA0,TA1,X);A=[ev(x).x for x in A1];TB,B=build(1);TC0,C0=build(2);TC1,C1=build(2,synthetic_column_ghost=True);assert TC1.n-TC0.n==n
    Ra,Rb,Rc=map(rows,(TA0,TB,TC0));rg=Random(519700+n);p=65521
    def fingerprint(T):
        U=[0,*[rg.randrange(p) for _ in range(T.n)]];r=lambda k:U[k] if k>=0 else -U[-k]
        for k,a,b in T.code[T.n+1:]:U.append((r(a)+r(b)if k=='A'else r(a)*b.numerator*pow(b.denominator,-1,p))%p)
        return U
    F0,F1=fingerprint(TA0),fingerprint(TB)
    support=[i for i in range(len(tags)) if ((F0[abs(A[i])] or Ra(A[i])) and (F1[abs(B[i])] or Rb(B[i])))]
    @cache
    def df(i):
        if i<0:return {p:-v for p,v in df(-i).items()}
        if i<=TC0.n:return {}
        if i<=TC1.n:return {i-TC0.n-1:F(1)}
        k,x,y=TC1.code[i]
        if k=='S':return {j:v*y for j,v in df(x).items()}
        return apply(dict(df(x)),df(y),F(1))
    H=defaultdict(list);fixed=set();g0={} if h is None else {(2*d)*(2*d-len(K))+j:F(-1) for j in (h,d-1)}
    for i in support:
        L=df(C1[i]);R=dict(Rc(C0[i]));apply(R,g0,L.get(n-1,F(0)))
        if not L:
            if not R:fixed.add(i)
            continue
        s=L[min(L)];H[tuple((a,v/s)for a,v in sorted(L.items())),tuple((a,-v/s)for a,v in sorted(R.items()))].append(i)
    G=[(dict(L),dict(R),V)for (L,R),V in H.items()]
    pure=set();rules=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text())
    for W in combinations(K,3):
        for U in rules:
            for (k,F0,z),q in U['terms']:pure.add(I[tkey((k,tuple(W[i]for i in F0),z))])
    forbidden=pure|{i for i in support if tags[i][0]=='column' and tags[i][2]==5 and tags[i][1][0] in K}
    base=System()
    for q in K:assert base.add({q:F(1)},{},('balance',q))[0]==1
    if h is not None:assert base.add({n-1:F(1)},{},('keep_synthetic_form',h))[0]==1
    oldzeros=[i for i,(_,R,V) in enumerate(G) if not R];protect=base.copy()
    for j in oldzeros:assert protect.add(G[j][0],{},j)[0]>=0
    Zold=fixed|{i for j in oldzeros for i in G[j][2]}
    rank0=len(support)-len(Zold)-2*comb(len(K),3)-len(K)
    observable=base.copy()
    for X,Y,V in G:observable.add(X,{},'observer')
    cap=len(observable.R)
    print('A/B present',len(support),'C ghosts',n,'protected rank',len(protect.R),'observable ghost rank',cap,'cohorts',dict(Counter(len(V) for L,R,V in G)),'baseline expected',rank0,flush=True)
    T=[i for i,(_,_,V)in enumerate(G)if not any(j in forbidden for j in V)];normal=[i for i in T if G[i][1]]
    menus=[(protect,normal),(base,sorted(T,key=lambda i:(-len(G[i][2]),len(G[i][1]),len(G[i][0]),i))),(base,sorted(T,key=lambda i:(-len(G[i][2]),len(G[i][0]),len(G[i][1]),i)))]
    out=[]
    for k,(A0,menu)in enumerate(menus):
        Q=A0.copy();J=[]
        for i in menu:
            X,Y,V=G[i];z,_=Q.add(X,Y,i)
            if z>0:J.append(i)
            if len(Q.R)==cap:break
        F0=Q.solution(n);Z=set(fixed)
        for X,Y,V in G:
            R=dict(Y)
            for j,w in X.items():apply(R,F0[j],-w)
            if not R:Z.update(V)
        score=len(support)-len(Z)-2*comb(len(K),3)-len(K)
        row=dict(path=k,independent=len(Q.R),score=score,vs_reference=score-rank0,forbidden_kill=len((Z-Zold)&forbidden),old_reopened=len(Zold-Z),extra_dead=len(Z-Zold),restored_tags=[tags[i] for i in sorted(Zold-Z)],removed_tags=[tags[i] for i in sorted(Z-Zold)],selected=[ [tags[j]for j in G[i][2]]for i in J],fill=[[[i,str(w)]for i,w in sorted(s.items())]for s in F0])
        out.append(row);print({a:v for a,v in row.items()if a not in ('selected','fill','restored_tags','removed_tags')},flush=True)
    R=dict(n=n,K=K,target=h,A_variant=variant,shape=[2*d-len(K),n,n],baseline=rank0,preparations=len(support),ghost_space=n,protected_rank=len(protect.R),observed_rank=cap,fixed_zero=len(fixed),scout_scope='only X synthetic C column moving, A physical chart fixed, preserving prior selected-column color identities; candidate rank includes optimistic cubic and group unless zero masks checked',trials=out,secs=time.monotonic()-time0)
    (HERE/(f'B-E51-SYNTHETIC-C-n{n}-k{len(K)}'+(f'-h{h}-{variant}' if variant else '')+'.json')).write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3])if len(sys.argv)>3 else None,sys.argv[4]if len(sys.argv)>4 else None)
