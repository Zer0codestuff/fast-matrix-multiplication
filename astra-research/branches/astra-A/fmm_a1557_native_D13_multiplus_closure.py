"""Small exact all-pairs local envelope census and direct minimum abstract distance to glue."""
from pathlib import Path
import itertools as it,json,collections as co,functools
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1464_completion_packet_barrier_and_jacobian import packets
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1316_one_plus_marginal_closure_census import extend
def main():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json')
 from fractions import Fraction as R
 import sys
 held=int(sys.argv[1]);h=held
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=pivots([{i:R(v)for i,v in H['formula'][0][2]}])
 C=[[residue(v,L)if h==g else v for g,v in enumerate(F)]for F in S[-14:]]
 C=[F for F in C if all(F)];assert len(C)==13
 G,Q=packets(C);N=len(G)
 B=[[[bit(z)for z in T]for T in U]for U in Q]
 @functools.lru_cache(maxsize=None)
 def cls(A):
    I=set(A);M=[extend({},[x for i in I for x in B[i][h]])for h in range(3)];T=[]
    while True:
        j0=len(I)
        for j in range(N):
            if j in I:continue
            for h in range(3):
                X=[u for i in I for u in Q[i][h]]
                # Always exact when a binary shadow is potentially too small.
                q=len(M[h]);V=extend(M[h],B[j][h]);
                if len(V)==q+len(B[j][h]) and q==len(pivots(X)):continue
                q=len(pivots(X));p=len(pivots(X+Q[j][h]))
                if p<q+len(Q[j][h]):
                    I.add(j);T.append([j,h]);M=[extend(M[k],B[j][k])for k in range(3)];break
        if j0==len(I):break
    return tuple(sorted(I)),tuple(T)
 p=list(it.combinations(range(N),2));one={};H=co.Counter();V=co.defaultdict(list)
 size=lambda U:sum(len(G[j])for j in U)
 for A in p:
    R,T=cls(A);one[A]=R;H[(len(R),size(R))]+=1
 print('packets',G,'one plus',H,flush=True)
 for i,j in it.combinations(p,2):
    if set(one[i])&set(one[j]):
        U=tuple(sorted(set(one[i])|set(one[j])));K,T=cls(U);V[K].append([i,j,T])
    else:
        K0,L=one[i],one[j];cross=False
        for h in range(3):
            U=list(pivots(u for i0 in K0 for u in Q[i0][h]).values())
            W=list(pivots(u for j0 in L for u in Q[j0][h]).values())
            if len(pivots(U+W))<len(U)+len(W):cross=True;break
        if cross:
            U=tuple(sorted(set(K0)|set(L)));K,T=cls(U);V[K].append([i,j,T])
 hist=co.Counter((len(J),size(J))for J in V)
 print('two plus connected closures',hist,'global pairings',len(V.get(tuple(range(N)),[])),flush=True)
 ordered=sorted(V,key=lambda a:(-len(a),-size(a),len(V[a])))
 for q in ordered[:10]:print('largest',q,'terms',size(q),'seeds',len(V[q]),'sample',V[q][0],flush=True)
 with Path(f'FMM-A1557-native-D13-h{held}-multiplus-closure-result.json').open('x')as file:json.dump(dict(packets=G,one=[(a,b)for a,b in one.items()],one_hist=list(H.items()),two=[(k,V[k])for k in ordered],hist=list(hist.items())),file,indent=2)
if __name__=='__main__':main()
