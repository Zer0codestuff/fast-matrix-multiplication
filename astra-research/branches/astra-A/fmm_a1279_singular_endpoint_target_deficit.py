"""Measure target span deficit at singular endpoints; add only genuinely needed rank-one atoms."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load,native,rankadd,modpoly
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import samebank,normalize,quotient,axis_eval,coordinate_target
def dirs(S,K,h,g):
    N=samebank(S,K,h,g);B={};U=[]
    for tag,V in native(S):
        R=normalize(S,V,h,g)
        if any((j%108)//36==h for j in R):continue
        rankadd(modpoly(R),B)
    for X in sorted(N,key=lambda d:(len({k//108 for k in d}),len(d))):
        if rankadd(modpoly(X),B):U.append(X)
    return U
def test(S,X,h,g,t):
    ids,A,B,Y,M=quotient(S,X,h,g)
    n=len(ids);V=[]
    for j in range(n):
        U={i:Q(int(i==j))+t*A[j].get(i,0)for i in range(n)if Q(int(i==j))+t*A[j].get(i,0)}
        U.update({n+i:t*v for i,v in B[j].items()});V.append(U)
    L=pivots(V);drop=n-len(L)
    W=pivots(residue(X,L)for X in Y);miss=len(W)
    if not drop:return drop,miss,None
    T=axis_eval(S,ids,h,g,M,t)
    V0=[outer(F[g],F[h])for F in T]
    pvt,ker=dependencies(V0)
    assert len(ker)==drop
    dependent={max(k)for k in ker}
    left=[i for i in range(len(T))if i not in dependent]
    assert len(left)==len(T)-drop
    Q0=[V0[i]for i in left]
    Pa=pivots(Q0)
    b=3-h-g
    RHS=[{} for _ in range(36)]
    for F in S:
        A=outer(F[g],F[h])
        for j,c in F[b].items():m.add(RHS[j],A,c)
    R0=pivots(residue(w,Pa)for w in RHS);assert len(R0)==miss
    if miss>=drop:return drop,miss,None
    pool=[]
    for i in ids:
        pool.append((S[i][g],S[i][h],('original',i)))
    # Any later column search may choose a new dyad from a different source pair.
    for i,j in it.product(ids,repeat=2):
        if i!=j:pool.append((T[i][g],S[j][h],('cross',i,j)))
    R=[];H=[]
    for A,B,tag in pool:
        X=residue(outer(A,B),Pa)
        if X and not residue(X,R0):R.append(X);H.append((A,B,tag))
    K=pivots(R)
    if len(K)!=miss:return drop,miss,None
    dep={max(z)for z in dependencies(R)[1]}
    addrows=[(A,B,tag)for i,(A,B,tag)in enumerate(H)if i not in dep]
    assert len(addrows)==miss
    L=[T[i]for i in left]
    for A,B,tag in addrows:
        F=[{}, {}, {}];F[g]=A;F[h]=B;L.append(F)
    Q0=[outer(F[g],F[h])for F in L]
    K=[]
    for j,F in enumerate(RHS):
        Z=coordinate_target(Q0,F)
        assert Z is not None
        K.append(Z)
    for i,F in enumerate(L):F[b]={j:K[j][i]for j in range(36)if i in K[j]}
    V=[F for F in L if all(F)];m.brent(V)
    return drop,miss,(V,[z[-1]for z in addrows])
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1278-fixed-bank-krylov-six-square-result.json').read_text())
    out=[]
    for G in R:
        h,g=G['fixed'],G['varied'];U=dirs(S,K,h,g);C=co.Counter()
        for E in G['exceptions']:
            t=Q(E['t']);j=E['direction'];drop,miss,V=test(S,U[j],h,g,t)
            assert drop==E['drop']
            C[drop,miss]+=1;D=dict(E,missing_target_rank=miss);out.append(D)
            if miss<drop:print('slack',D,flush=True)
            if V:
                W,added=V;D['shortened']=len(W);D['added']=added
                print('exact',D,flush=True)
                m.dump_tape(f'A1236/singular-endpoint-{h}-{g}-{j}-exact-{len(W)}.json',W,D.copy())
                if len(W)<=152:raise SystemExit('verified 152 or below')
        print(h,g,dict(C),flush=True)
    with Path('FMM-A1279-singular-endpoint-target-deficit-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
