"""Recompute exact packets and one-plus closure for the freshly materialized rank153 seed."""
from pathlib import Path
import itertools as it,json,collections as co,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,outer
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');assert m.brent(S)==36**3
 G=[[i]for i in range(len(S))]
 def base(J,h):return list(pivots(S[i][h]for i in J).values())
 def options(U,V):
    N=[len(Q)for Q in U];K=[len(Q)for Q in V]
    for h in range(3):
        q,p=N[h],K[h]
        A=U[h]+V[h]
        if len(extend({},[bit(z)for z in A]))<q+p and len(pivots(A))<q+p:return h
    return None
 R=0
 while True:
    B=[[base(I,h)for h in range(3)]for I in G];T=[]
    for i,j in it.combinations(range(len(G)),2):
        if options(B[i],B[j])is not None:T.append((i,j))
    if not T:break
    C={i:{i}for i in range(len(G))}
    for i,j in T:
        u=C[i]|C[j]
        for k in u:C[k]=u
    G=[sorted(it.chain.from_iterable(G[k]for k in q))for q in sorted({tuple(sorted(x))for x in C.values()})];R+=1
 W=[];bb=[]
 for n,I in enumerate(G):
    A=[base(I,h)for h in range(3)];B=[]
    for h in range(3):
        p,k=dependencies([S[i][h]for i in I]);q={max(z)for z in k}
        assert len(I)-len(q)==len(A[h])
        B.append([I[j]for j in range(len(I))if j not in q])
    W.append(dict(I=I,bases=B));bb.append([list(S[i][h]for i in B[h])for h in range(3)])
 OO=[];rGrid=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3;E=[outer(u,v)for A in bb for u,v in it.product(A[a],A[b])]
    z=len(pivots(E));rGrid.append((len(E),z))
 print('packets',len(G),dict(co.Counter(map(len,G))),'grid',rGrid,flush=True)
 V=[[[bit(z)for z in L]for L in A]for A in bb]
 N=len(G);closures=co.defaultdict(list);counts=co.Counter();discrep=co.Counter()
 time0=time.monotonic()
 for ij in it.combinations(range(N),2):
    K=set(ij);A=[extend({},V[ij[0]][h]+V[ij[1]][h])for h in range(3)];rec=[]
    while True:
        b0=len(K)
        for k in range(N):
            if k in K:continue
            for h in range(3):
                if len(extend(A[h],V[k][h]))==len(A[h])+len(V[k][h]):
                    # If modular basis has full rank or rational rank matches, independent.
                    continue
                C=[z for j in K for z in bb[j][h]];q=len(pivots(C));r=len(pivots(C+bb[k][h]))
                if r<q+len(bb[k][h]):
                    K.add(k);rec.append([k,h]);A=[extend(A[i],V[k][i])for i in range(3)];break
                else:discrep['mod_only']+=1
        if b0==len(K):break
    if len(K)>2:
        # Closure final rank parity validates all modular non-contact skips.
        for h in range(3):
            assert len(pivots(z for j in K for z in bb[j][h]))==len(A[h]),(K,h)
        closures[tuple(sorted(K))].append([ij,rec])
    counts[(len(K),sum(len(G[j])for j in K))]+=1
 print('1-plus closures',dict(counts),'distinct nontrivial',len(closures),'mod exceptions',discrep,'seconds',round(time.monotonic()-time0,1),flush=True)
 for K,Q0 in sorted(closures.items(),key=lambda g:(sum(len(G[j])for j in g[0]),len(g[0])),reverse=True)[:4]:
    J=sorted(set(it.chain.from_iterable(G[j]for j in K)));print('large',len(K),len(J),J,len(Q0),flush=True)
 with Path('FMM-A1458-new-rank153-seed-contact-census-result.json').open('x')as file:json.dump(dict(packets=W,grid=rGrid,dist=[(k,v)for k,v in counts.items()],larger=[(K,A)for K,A in closures.items()]),file,indent=2)
if __name__=='__main__':main()
