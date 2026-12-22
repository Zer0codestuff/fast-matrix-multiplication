"""Find a new dyad in the one-dimensional missing global target class."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,functools,sys
import z3
import fmm_a1237_portal_native_shears as m
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import axis_eval,quotient
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
def endpoint(S,U,E):
    h,g=E['axis'],E['varied'];X={}
    for Q0 in E['chosen']:
        t=Q(Q0['t']);j=Q0['direction'];m.add(X,U[j],t)
    ids,A,B,Y,M=quotient(S,X,h,g)
    T=axis_eval(S,ids,h,g,M,Q(1))
    C=[outer(F[g],F[h])for F in T]
    b=3-h-g
    RHS=[{} for _ in range(36)]
    for F in S:
        A=outer(F[g],F[h])
        for j,c in F[b].items():m.add(RHS[j],A,c)
    P0=pivots(C);R=[residue(x,P0)for x in RHS];G=pivots(R)
    assert len(P0)+len(G)==153
    X=next(V for V in G.values())
    return C,X,T,RHS
def bits(A):
    return sum(int(Q(x).numerator%2)<<(Q(i).numerator)for i,x in A.items()if x and Q(x).denominator%2)
def quot(A,p=2):
    K={}
    for j in A:
        assert all(Q(v).denominator%2 for v in j.values())
        x=bits(j)
        for k,r in K.items():
            if x>>k&1:x^=r
        if x:K[x.bit_length()-1]=x
    return K
def coordinates(K):
    T={}
    for k in range(1296):
        x=1<<k
        for i,r in K.items():
            if x>>i&1:x^=r
        T[k]=x
    return T
def modverify(A,pair,X):
    K=quot(A);C=coordinates(K)
    z=bits(X)^bits(outer(*pair))
    for k,r in K.items():
        if z>>k&1:z^=r
    return not z
def try_sat(D,X,tag):
    P0=quot(D);q=bits(X)
    for k,r in P0.items():
        if q>>k&1:q^=r
    assert q and len(P0)==len(pivots(D))
    C=coordinates(P0);F=co.defaultdict(list)
    for k,r in C.items():
        while r:
            j=r.bit_length()-1;r^=1<<j;F[j].append(k)
    a=[z3.Bool(f'a_{i}')for i in range(36)]
    b=[z3.Bool(f'b_{i}')for i in range(36)]
    T=[z3.And(a[i],b[j])for i,j in it.product(range(36),repeat=2)]
    S=z3.Solver();S.set(timeout=18000)
    for i,L in F.items():
        u=[T[j]for j in L]
        p=functools.reduce(lambda a,b:z3.Xor(a,b),u)
        S.add(p if q>>i&1 else z3.Not(p))
    status=S.check();print(tag,'XOR vars',len(T),'constraints',len(F),'outcome',status,flush=True)
    if status==z3.sat:
        W=S.model();A={i:Q(1)for i,x in enumerate(a)if z3.is_true(W.eval(x,model_completion=True))}
        B={i:Q(1)for i,x in enumerate(b)if z3.is_true(W.eval(x,model_completion=True))}
        assert modverify(D,(A,B),X)
        return 'sat',[list(A),list(B)]
    return str(status),None
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    out=[]
    for G in R:
        if not G['candidates']:continue
        h,g=G['h'],G['g'];U=dirs(S,K,h,g)
        L=[]
        for i,E in enumerate(G['candidates']):
            if E['exact_saved']<1 or i>=4:continue
            D,X,T,RHS=endpoint(S,U,E)
            P0=pivots(D)
            if any(len(P)==len(P0) and all(not residue(w,P)for w in P0.values()) and not residue({**{}},P)
                   and all(not residue(w,pivots([X,*P0.values()]))for w in L0.values()) for P,L0 in L):
                print('duplicate skipped',i,flush=True);continue
            L.append((P0,pivots([X,*P0.values()])))
            try:
                status,Z=try_sat(D,X,i)
            except AssertionError as ae:
                print(i,'incompatible parity ranks',flush=True);status='parity-blocked';Z=None
            z=dict(index=i,case=E,rank=len(P0),missing={str(j):str(v)for j,v in X.items()},status=status,solution=Z)
            out.append(z)
    with Path('FMM-A1282-rankone-joint-pole-exit-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
