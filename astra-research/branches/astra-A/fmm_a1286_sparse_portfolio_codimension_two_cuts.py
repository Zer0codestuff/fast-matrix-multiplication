"""Low-support annihilator cuts across pole seeds, exact projected carrier spans."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,random,json
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1281_static_pair_carrier_cuts import carriers,cut_vectors,restrict
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
P=m.P
def fastcut(R,C):
    I=set().union(*(X.keys()for X in C));need=len(I)-len(C)
    Z=[]
    for E in R:
        if not I & E['support']:continue
        X=[{i:v for i,v in W.items()if i in I}for W in E['span']]
        V=restrict(X,[{} for _ in X],C)
        Z.extend(A for A,B in V if A)
    return len(dependencies(Z,P)[0]),need
def build(S,R,C,h,g):
    W=[]
    for E in R:
        U=restrict(E['span'],E['left'],C)
        W.extend((Z,A,E['ray'])for Z,A in U if Z)
    basis,K=dependencies([Z for Z,_,_ in W])
    assert len(basis)==len(S)-len(C)
    drop={max(Z)for Z in K};J=[t for i,t in enumerate(W)if i not in drop]
    assert len(J)==len(S)-len(C)
    b=3-h-g
    Y=[{i:F[b][v]for i,F in enumerate(S)if v in F[b]}for v in range(36)]
    U=[coordinate_target([Z for Z,_,_ in J],X)for X in Y]
    assert all(X is not None for X in U)
    T=[]
    for i,(_,A,B)in enumerate(J):
        Z=[{}, {}, {}];Z[h]=B;Z[g]=A;Z[b]={k:X[i]for k,X in enumerate(U)if i in X};T.append(Z)
    T=[F for F in T if all(F)];m.brent(T)
    return T
def main():
    H=json.loads(Path('FMM-A1284-pole-seed-portfolio-carrier-survey-result.json').read_text())
    out=[]
    for F in H:
        S=load(F['source'])
        for E in F['extras']:
            h,g=E['fixed'],E['varied'];R=carriers(S,h,g)
            for V in R:V['support']=set().union(*(x.keys()for x in V['span']))
            P0=cut_vectors(S,3-h-g,limit=110)
            touch=set().union(*(X['support']for X in R if not X['native']))
            counts=co.Counter();witness=[]
            for n in (1,2):
                for I in it.combinations(range(len(P0)),n):
                    C=[P0[i]for i in I]
                    if any(not touch&A.keys()for A in C):continue
                    k,L=fastcut(R,C)
                    counts[n,L-k]+=1
                    if k==L:
                        U=build(S,R,C,h,g)
                        z=dict(source=F['source'],fixed=h,varied=g,cuts=[[[i,str(v)]for i,v in W.items()]for W in C],
                               terms=len(U),cut_indices=I)
                        witness.append(z);print('exact shrink',z,flush=True)
                        m.dump_tape(f'A1236/carrier-cut-{Path(F["source"]).stem}-{h}-{g}-{len(witness)}-exact-{len(U)}.json',U,z.copy())
                        if len(U)<=152:raise SystemExit('verified 152 or below')
            print(Path(F['source']).name,h,g,len(P0),dict(counts),'successful',len(witness),flush=True)
            out.append(dict(source=F['source'],h=h,g=g,cuts=len(P0),counts=[[list(k),v]for k,v in sorted(counts.items())],witness=witness))
    with Path('FMM-A1286-sparse-portfolio-codim2-cuts-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
