"""Global fixed-packet obstruction for shared-line completions, plus local CP tangent size."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import residue,outer,pivots
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def packets(S):
    G=[[i]for i in range(len(S))]
    while True:
        B=[[list(pivots(S[i][h]for i in J).values())for h in range(3)]for J in G]
        hits=[]
        for i,j in it.combinations(range(len(G)),2):
            if any(len(pivots(A+D))<len(A)+len(D)for A,D in zip(B[i],B[j])):hits.append((i,j))
        if not hits:return G,B
        U={k:{k}for k in range(len(G))}
        for i,j in hits:
            W=U[i]|U[j]
            for k in W:U[k]=W
        G=[sorted(it.chain.from_iterable(G[i]for i in W))for W in sorted({tuple(sorted(x))for x in U.values()})]
def jacobian(S):
    d=tuple(map(len,marginal_pivots(tensor(S))))
    assert d==(9,9,9)
    P=marginal_pivots(tensor(S))
    T=[ [{i:F[h][t]for i,t in enumerate(P[h])if t in F[h]}for h in range(3)]for F in S]
    J=[];names=[]
    for i,F in enumerate(T):
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            for j in range(9):
                if h<2 and j==min(F[h]):continue
                q={}
                for u,v in it.product(F[a],F[b]):
                    k=tuple({h:j,a:u,b:v}[g]for g in range(3));q[k]=F[a][u]*F[b][v]
                names.append((i,h,j));J.append(q)
    F=[]
    for p in (101,1009,65537,m.P):
        A,K=dependencies(J,p);F.append(dict(p=p,rank=len(A),columns=len(J),nullity=len(K)))
    A,K=dependencies(J)
    print('jac exact',len(A),len(K),'mod',F,flush=True)
    return dict(exact=dict(rank=len(A),nullity=len(K),columns=len(J)),mod=F,variables=names,
                kernel=[[[i,str(v)]for i,v in W.items()]for W in K])
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json'); C=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 L={i:Q(v)for i,v in A['formula'][0][2]};P=pivots([L]);G,B=packets(C)
 print('packets',G,flush=True)
 E=[]
 for h,g in [(0,1),(1,2),(2,0)]:
    k=3-h-g;W=[];I=[];singles=[]
    for j,S in enumerate(B):
        U0=list(pivots(residue(u,P)for u in S[g]).values())
        W.extend(outer(u,v)for u,v in it.product(U0,S[k]));I.extend([j]*(len(U0)*len(S[k])))
        if len(U0)<len(S[g]):
            assert len(G[j])==1 and not U0
            singles.append(G[j][0])
    q=len(pivots(W));assert len(W)==q and len(singles)==1
    E.append(dict(ext_mode=h,quotient=g,gridcols=len(W),rank=q,only_slot=singles[0]))
    print(E[-1],flush=True)
 assert len({A['only_slot']for A in E})==3
 J=jacobian(C)
 with Path('FMM-A1464-completion-packet-barrier-and-jacobian-result.json').open('x')as file:json.dump(dict(packets=G,extension=E,jacobian=J),file,indent=2)
if __name__=='__main__':main()
