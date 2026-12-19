"""Exact affine Γ candidate cohorts on B or C following the coupled A/C lift."""
from fractions import Fraction as F
from collections import defaultdict, Counter
from functools import cache
from pathlib import Path
from itertools import combinations
from random import Random
import sys,time,json
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,trace,Tape,N,E
from compile_E51_arithmetic import reverse_gap_formula,full_portfolio,multishear
from E37_odd_deleted_row_fill import tkey
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from materialize_E51_synthetic_C import exchange_A
HERE=Path(__file__).resolve().parent

def run(n,K,h,leg,hole=None):
    d=n//2;a=2*d-len(K);M=raw_module(n,False);P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));_,proj,_,_=multishear(n,K);start=time.monotonic()
    tags=tuple((k,w,s)for f,T in trace(M,d)for k,w,s in T);I={tkey(t):i for i,t in enumerate(tags)}
    build=lambda p,**kw:build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
    A0,V0=build(0);A1,V1=build(0,row_ghost=True);X=reverse_gap_formula(A0,V0,I,K,d,True);X,swaps=exchange_A(A0,A1,V0,V1,I,tags,X,K,d,h,'final' if hole is not None else 'full')
    av=transfer(A0,A1,X);A=tuple(av(v).x for v in V1)
    B0,B=build(1);C0,_=build(2);C1,V1C=build(2,synthetic_column_ghost=True);Y=[C0.zero]*n
    Y[-1]=-C0.atom(2*d*a+h)-C0.atom(2*d*a+d-1)
    cv=transfer(C0,C1,Y);C=tuple(cv(v).x for v in V1C)
    TT=(A0,B0,C0);U=(A,B,C);TG,VG=build(leg,synthetic_column_ghost=leg==2,free_gamma=True)
    @cache
    def df(i):
        if i<0:return -df(-i)
        if i<TG.n:return F(0)
        if i==TG.n:return F(1)
        op,u,v=TG.code[i];return df(u)*v if op=='S' else df(u)+df(v)
    rp=Random(519700+n);p=1000000007
    def fp(T):
        U=[0,*[rp.randrange(p) for _ in range(T.n)]];r=lambda k:U[k] if k>=0 else -U[-k]
        for k,a,b in T.code[T.n+1:]:U.append((r(a)+r(b)if k=='A'else r(a)*b.numerator*pow(b.denominator,-1,p))%p)
        return U
    FF=tuple(map(fp,TT));rr=tuple(map(rows,TT));live=[(j,i)for j,i in enumerate(range(3)) if i!=leg]
    support=[i for i in range(len(tags)) if all(FF[l][abs(U[l][i])] or rr[l](U[l][i]) for j,l in live)]
    R=defaultdict(list);old0=[]
    for i in support:
        w=df(VG[i])
        if not w:continue
        row=dict(rr[leg](U[leg][i]));
        if hole is not None:row.pop(hole[1]*a+hole[0],None)
        if not row:old0.append(i);continue
        key=tuple((j,-v/w)for j,v in sorted(row.items()));R[key].append(i)
    rules=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text());guard=set()
    for trial in combinations(K,3):
        for b in rules:
            for (k,v,s),_ in b['terms']:guard.add(I[tkey((k,tuple(trial[u]for u in v),s))])
    top=sorted(((-len(V),tuple(tags[V[0]]),v,V)for v,V in R.items()),key=lambda q:q[:2])[:48]
    results=[dict(zeros=-size,lost=len(old0),net=-size-len(old0),pure_overlap=len(set(V)&guard),new=[tags[i]for i in V],fill=[(j,str(z))for j,z in v])for size,_,v,V in top]
    doc=dict(n=n,K=K,C_target=h,leg=leg,hole=hole,raw_AB_or_AC_support=len(support),old_reopened=[tags[i]for i in old0],cohort_count=len(R),cohort_histogram=dict(Counter(map(len,R.values()))),largest=results,secs=time.monotonic()-start)
    (HERE/(f'B-E51-SYNTHETIC-GAMMA-n{n}-k{len(K)}-h{h}-leg{leg}'+('' if hole is None else '-hole'+'-'.join(map(str,hole)))+'.json')).write_text(json.dumps(doc,indent=2)+'\n')
    print({k:v if k!='largest' else [(q['net'],q['pure_overlap'],q['new'])for q in v[:8]]for k,v in doc.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3]),int(sys.argv[4]),tuple(map(int,sys.argv[5].split(',')))if len(sys.argv)>5 else None)
