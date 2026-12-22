"""Materialize abstract global starts in the only unsettled 21-slot core."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1410_targeted_two_step_contact_exposure import expose,contacts
from fmm_a1371_realize_connected_contact_cascade import plus,flip,action
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten

def mul(A,c):return {j:v*c for j,v in A.items()if v*c}
def combine(A,B):
 W=A.copy();m.add(W,B,1);return W
def pivot(P):
 return list(pivots(P).values())
def pack(M,K):return [z for j in sorted(K)for z in M[j]]
def deduct(W,I,A,C):
    c=coordinate_target(I,W)
    if c is None:return
    U={};V={}
    for i,z in c.items():
        if i<len(A):m.add(U,A[i],z)
        else:m.add(V,C[i-len(A)],z)
    if not U or not V:return
    assert combine(U,V)==W
    return U,V

def first(M,I,K,rr,t0):
    i,j=I;A,B=M[i],M[j];outside={k:M[k]for k in K if k not in I}
    traces=[];see=set();best=2
    for h,k,W in contacts(A+B,outside):
        if time.monotonic()-t0>125:break
        x=pivot(U[h]for U in A);y=pivot(U[h]for U in B)
        Z=deduct(W,x+y,x,y)
        if Z is None:continue
        L,R=Z
        aa=expose(A,h,L);bb=expose(B,h,R);cc=expose(M[k],h,W)
        if None in (aa,bb,cc):continue
        for perm in (0,1):
            C0,l,_=aa if not perm else bb;C1,r,_=bb if not perm else aa;C2,c,_=cc
            q0,q1=(L,R)if not perm else (R,L)
            p0=min(q0);p1=min(q1)
            alpha=q0[p0]/C0[l][h][p0];beta=-q1[p1]/C1[r][h][p1]
            for a,b in [(1,1),(-1,1),(Q(1,2),1)]:
                try:F=plus(C0[l],C1[r],h,alpha,beta,Q(a),Q(b))
                except AssertionError:continue
                for tt in (Q(1),Q(-1)):
                    U,V=flip(F[0],C2[c],h,tt)
                    H=[*(F0 for n,F0 in enumerate(C0)if n!=l),*(F0 for n,F0 in enumerate(C1)if n!=r),
                       U,*F[1:],*(V if n==c else F0 for n,F0 in enumerate(C2))]
                    if not all(all(z for z in G)for G in H):continue
                    active=set(I)|{k};assert tensor(H)==tensor(pack(M,active))
                    R0=[(u,v)for u in K if u not in active for v in M[u]]
                    S=[*H,*(v for u,v in R0)];L0=[*([frozenset(active)]*len(H)),*(frozenset([u])for u,v in R0)]
                    path=[]
                    while (q:=action(S,L0,active,rr))is not None:
                        S,L0,active,h0=q;path.append(h0)
                    if len(active)<best:continue
                    if not all(all(z for z in G)for G in S):continue
                    U0=[F0 for F0,J in zip(S,L0) if J&active]
                    assert tensor(U0)==tensor(pack(M,active))
                    key=factor_key(U0)
                    if key in see:continue
                    see.add(key);meta=dict(sources=I,target=k,axis=h,perm=perm,coef=[str(alpha),str(beta),str(a),str(b),str(tt)],path=path,packets=sorted(active))
                    if len(active)>best:best=len(active);traces=[]
                    traces.append((active,U0,meta))
                    if len(traces)>=16 and best>=len(K):return traces
    return traces
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:];F=S[:-21]
 A=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())
 G=A['packets'];M={k:[T[i]for i in J]for k,J in enumerate(G)};Q0={tuple(a):tuple(b)for a,b in A['one']};N=len(G)
 global0=next(rows for new,rows in A['two']if len(new)==N)
 rr=random.Random(1471);rr.shuffle(global0);time0=time.monotonic();R=[];Z={};best=21;cov=0
 for a,b,steps in global0:
    if time.monotonic()-time0>125:break
    a,b=tuple(a),tuple(b);qa,qb=Q0[a],Q0[b]
    if set(qa)&set(qb):continue
    for v in (a,b):
        if v not in Z:
            Z[v]=first(M,v,Q0[v],rr,time0)
            print('first',v,'abstract',Q0[v],'physical',max((len(A)for A,_,_ in Z[v]),default=0),'variants',len(Z[v]),flush=True)
    for (ia,U,u),(ib,V,v) in it.product(Z[a],Z[b]):
        if time.monotonic()-time0>125:break
        J=ia|ib
        T0=[*U,*V,*pack(M,set(M)-J)]
        assert tensor(T0)==tensor(T)
        Q=[*([frozenset(ia)]*len(U)),*([frozenset(ib)]*len(V)),*(frozenset([j])for j in sorted(set(M)-J)for _ in M[j])]
        act=set(ia);path=[]
        while (q:=action(T0,Q,act,rr))is not None:
            T0,Q,act,z=q;path.append(z)
        if not all(all(z for z in G)for G in T0):continue
        if not (act&ib):continue
        Y=shorten(T0);assert tensor(Y)==tensor(T)
        if len(act)>cov or len(Y)<best:
            if len(act)>cov:cov=len(act)
            if len(Y)<best:best=len(Y)
            assert m.brent([*F,*Y])==36**3
            L=dict(sources=[a,b],active=sorted(act),prep=[u,v],path=path,local_rank=len(Y))
            print('full rank',len(Y)+len(F),'actual coverage',len(act),'steps',path,flush=True)
            m.dump_tape(f'FMM-A1471-global-local-two-plus-c{len(act)}-r{len(F)+len(Y)}-{len(R)}.json',[*F,*Y],L.copy())
            R.append(L)
            if best<21:break
    if best<21:break
 with Path('FMM-A1471-realize-global-local-two-plus-result.json').open('x')as file:json.dump(dict(hits=R,best=best,coverage=cov),file,indent=2)
if __name__=='__main__':main()
