"""Constructive exact low-rank completion of smallest joint pole exit."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,math,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint
from fmm_a1287_joint_pole_missing_slice_partners import coefficients
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1269_cross_bank_contact_exact_pilot import invert
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
def rows(M):
    D=co.defaultdict(dict)
    for k,v in M.items():D[k//36][k%36]=v
    return dict(D)
def cols(M):
    D=co.defaultdict(dict)
    for k,v in M.items():D[k%36][k//36]=v
    return dict(D)
def key(M):return tuple(sorted(M.items()))
def dot(u,v):
    if len(u)>len(v):u,v=v,u
    return sum(a*v.get(i,0)for i,a in u.items())
def parameters(M):
    U,V=rows(M),cols(M)
    ir=list(pivots(V.values()));ic=list(pivots(U.values()))
    assert len(ir)==len(ic)
    A=invert([[M.get(36*i+j,0)for j in ic]for i in ir])
    R=[V[j]for j in ic];C=[U[j]for j in ir]
    return ir,ic,A,R,C
def left(a,P):
    ir,ic,A,R,C=P
    u0=[a.get(j,0)for j in ir];x=[dot(dict(enumerate(u)),dict(enumerate(u0)))for u in A]
    B={}
    for v,c in zip(R,x):
        if c:m.add(B,v,c)
    return x if B==a else None
def right(b,P):
    ir,ic,A,R,C=P
    v0=[b.get(j,0)for j in ic]
    y=[sum(x*v for x,v in zip(a,v0))for a in zip(*A)]
    B={}
    for v,c in zip(C,y):
        if c:m.add(B,v,c)
    return v0 if B==b else None
def atoms(S,h,g):
    L=[(F[g],F[h])for F in S]
    for k in (0,1):
        H=co.defaultdict(list)
        for A,B in L:
            U,V=(B,A)if k else(A,B);H[m.ray(U)].append(V)
        for X,G in H.items():
            U=dict(X)
            for V,W in it.combinations(G,2):
                for s in (-1,1):
                    Z=V.copy();m.add(Z,W,s)
                    if Z:yield (Z,U)if k else(U,Z)
    yield from L
def all_moves(M,Pa,A,preserve=False):
    for i,(U,V,W) in enumerate(A):
        x=left(U,Pa);y=right(V,Pa)
        if x is None and y is None:continue
        if x is not None and y is not None:
            v=sum(a*b for a,b in zip(x,y))
            if v:yield i,-1/v
        if preserve:
            vals={Q(1),Q(-1)}
            for j,a in W.items():
                if j in M:
                    z=-M[j]/a
                    if abs(z)<=4 and z.denominator<=4:vals.add(z)
            for t in sorted(vals):yield i,t
def score(M,Pa,A):
    l=r=p=0
    for U,V,W in A:
        x=left(U,Pa);y=right(V,Pa)
        l+=x is not None;r+=y is not None
        if x is not None and y is not None:p+=bool(sum(a*b for a,b in zip(x,y)))
    return (len(Pa[0]),-p,-min(l,r),len(M))
def search(initial,A):
    Seen={};H=[]
    for X in initial:
        k=key(X)
        if k not in Seen:
            P=parameters(X);Seen[k]=0;H.append((score(X,P,A),X))
    best=100
    for tick in range(10):
        R=[]
        for s,X in sorted(H,key=lambda z:z[0])[:16]:
            if s[0]<best:best=s[0];print('best',tick,best,'support',len(X),flush=True)
            if s[0]<=2:return X
            P=parameters(X)
            for i,t in all_moves(X,P,A,preserve=tick<5):
                Y=X.copy();m.add(Y,A[i][-1],t);k=key(Y)
                if k in Seen:continue
                Seen[k]=tick+1
                Q0=parameters(Y)
                if len(Q0[0])<best:best=len(Q0[0]);print('best',tick+1,best,'support',len(Y),flush=True)
                if len(Q0[0])<=2:return Y
                R.append((score(Y,Q0,A),Y))
        H=sorted(R,key=lambda z:z[0])[:16]
        print('depth',tick+1,'frontier',len(R),'retained',len(H),flush=True)
        if not H:break
    return None
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    G=next(z for z in R if z['candidates']);h,g=G['h'],G['g'];U=dirs(S,K,h,g)
    C,X,T,Y=endpoint(S,U,G['candidates'][0])
    _,K=dependencies(C);drop={max(R)for R in K}
    J=[i for i in range(len(T))if i not in drop]
    D=[C[i]for i in J]+[X];B=coefficients(D,Y)
    J=[i for i,C in zip(J,B)if C]
    A=[]
    for U,V in atoms([T[i]for i in J],h,g):
        A.append((U,V,outer(U,V)))
    E=[X]
    # The original RHS for a nonzero slice is itself another legitimate representative.
    for j,c in B[-1].items():E.append({i:v/c for i,v in Y[j].items()})
    assert len(J)==151
    A0=pivots(C[i]for i in J);assert all(not residue(Z,A0)for _,__,Z in A)
    assert all(residue(E0,A0)==X for E0 in E)
    V=search(E,A)
    out=dict(kept=J,initial=[len(parameters(X)[0])for X in E],pool=len(A),result=None)
    if V:
        D=[C[i]for i in J]
        T=[T[i]for i in J]
        for A,B0 in matrix_decomp(rows(V)):
            F=[{}, {}, {}];F[g]=A;F[h]=B0;T.append(F);D.append(outer(A,B0))
        B=coefficients(D,Y);u=3-h-g
        for F,C in zip(T,B):F[u]=C
        T=[F for F in T if all(F)]
        m.brent(T)
        out['result']=len(T)
        m.dump_tape(f'A1236/joint-pole-rank2-exact-{len(T)}.json',T,out.copy())
        print('exact',len(T),flush=True)
    with Path('FMM-A1288-rank-two-missing-slice-search-result.json').open('x')as file:json.dump(out,file);file.write('\n')
if __name__=='__main__':main()
