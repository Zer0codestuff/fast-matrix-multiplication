"""Matched exact affine scout for distributing hidden coordinate cuts across A/C."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
import sys,json,time
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,drops,trace,N,System
from compile_E51_arithmetic import reverse_gap_formula,multishear
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply
from E37_odd_deleted_row_fill import tkey
HERE=Path(__file__).resolve().parent

def run(n,K,C):
    start=time.monotonic();d=n//2;A=tuple(h for h in K if h not in C);assert 3 in A and C and set(C)<set(K)<=set(range(3,d-1));P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False)
    old=drops(d,(0,),True);meta,proj,tagset,bad=multishear(n,K);tags=[(k,w,h)for f,T in trace(M,d)for k,w,h in T if(k,w,h)not in old];I={tkey(t):i for i,t in enumerate(tags)}
    build=lambda p,**kw:build_map(n,p,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj,**kw)
    A0,V0=build(0);A1,V1=build(0,row_ghost=True);X=reverse_gap_formula(A0,V0,I,A,d,True);Y={h:X[z*n:(z+1)*n]for z,h in enumerate(A)}
    aux=[v for h in K for v in Y.get(h,[A0.zero]*n)];At=transfer(A0,A1,aux);AA=rows(A0);AA1=[At(v).x for v in V1]
    B,YB=build(1);RB=rows(B)
    C0,U0=build(2);C1,U1=build(2,column_ghost=tuple(d+h for h in C));RC=rows(C0);assert C1.n-C0.n==n*len(C)
    @cache
    def df(i):
        if i<0:return {p:-v for p,v in df(-i).items()}
        if i<=C0.n:return {}
        if i<=C1.n:return {i-C0.n-1:F(1)}
        k,x,y=C1.code[i]
        if k=='S':return {j:v*y for j,v in df(x).items()}
        return apply(dict(df(x)),df(y),F(1))
    # Certified nonzero by a modular evaluation, exact sparse replay on zero residues only.
    from random import Random
    rg=Random(519700+n);p=65521
    def fingerprints(T):
        X=[0,*[rg.randrange(p) for _ in range(T.n)]];get=lambda i:X[i] if i>=0 else -X[-i]
        for k,a,b in T.code[T.n+1:]:X.append((get(a)+get(b) if k=='A' else get(a)*b.numerator*pow(b.denominator,-1,p))%p)
        return X
    X,YB0=fingerprints(A0),fingerprints(B)
    live=[i for i in range(len(tags)) if (X[abs(AA1[i])] or AA(AA1[i])) and (YB0[abs(YB[i])] or RB(YB[i]))]
    groups=defaultdict(list);fixed=set()
    for i in live:
        L=df(U1[i]);R=RC(U0[i]);
        if not L:
            if not R:fixed.add(i)
            continue
        s=L[min(L)];groups[tuple((k,w/s)for k,w in sorted(L.items())),tuple((k,-w/s)for k,w in sorted(R.items()))].append(i)
    G=[(dict(L),dict(R),V) for (L,R),V in groups.items()];available=C1.n-C0.n
    proof=System();protected=[i for i,(_,R,_)in enumerate(G) if not R];normal=[i for i,(_,R,_)in enumerate(G) if R]
    for i in protected:proof.add(G[i][0],{},i)
    oldzeros=len(fixed)+sum(len(G[i][2])for i in protected)
    print('surviving AB',len(live),'C zero-preservation',len(proof.R),'/',available,'C old zero products',oldzeros,'affine cohorts',Counter(len(V)for _,_,V in G),flush=True)
    base=D0=(8*d**3+54*d*d+76*d+9)//3-2*d*d-6*d-len(K)*(8*d+len(K))-2*comb(len(K),3)-1
    psets=[normal,sorted(range(len(G)),key=lambda i:(-len(G[i][2]),len(G[i][1]),len(G[i][0]),i)),sorted(range(len(G)),key=lambda i:(-len(G[i][2]),len(G[i][0]),i))]
    outputs=[];best=None
    for k,W in enumerate(psets):
        H=proof.copy() if k==0 else System();sel=[]
        for i in W:
            L,R,V=G[i];z,_=H.add(L,R,i)
            if z>0:sel.append(i)
            if len(H.R)==available:break
        if len(H.R)<available:continue
        F0=H.solution(available);kill=set(fixed)
        for L,R,V in G:
            Q=dict(R)
            for i,z in L.items():apply(Q,F0[i],-z)
            if not Q:kill.update(V)
        r=len(live)-len(kill)
        P0=dict(variant=k,rank_before_any_cubic=r,optimistic_rank_A_Cubic=r-2*comb(len(K),3),diff_from_E51= r-2*comb(len(K),3)-base,filled_cols=len(C),killed_C=len(kill),elapsed=time.monotonic()-start)
        print(P0,flush=True);outputs.append(P0)
        if best is None or r<best['rank_before_any_cubic']:
            best={**P0,'formula':[[[i,str(w)]for i,w in sorted(row.items())]for row in F0],'selected_groups':[[tags[j]for j in G[i][2]]for i in sel]}
    out=dict(n=n,K=K,A=A,C=C,shape=[2*d-len(K),n,n],space=available,protected_rank=len(proof.R),old_C_zeros=oldzeros,scope='split A hidden rows and C dual columns under same chosen shear; C group scout exact. Comparison optimistic grants every old E51 cubic even when C has destroyed a needed projection.',E51=base,observations=outputs,best=best)
    (HERE/f'B-E51-DUAL-PARTITION-n{n}-k{len(K)}-c{len(C)}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(','))))
