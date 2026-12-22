"""Simultaneous quotient bounds from cyclic unique spectral slots, no witness claim."""
from pathlib import Path
import itertools as it,json,collections as co,math
from fractions import Fraction as Q
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1237_portal_native_shears import P
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0]
 T={tuple(i):Q(z)for i,z in H['residual']}; d0=H['shape']
 R=tables(); A=[]
 for h in range(3):
    for i,(u,g,v)in enumerate(R[h]):
        j=[k for k,t in enumerate(R[g])if t[0]==v]
        assert len(j)==1 and R[g][j[0]][1:]==(h,u)
        if h<g:A.append(((h,i),(g,j[0])))
 assert len(A)==6
 profiles={J:frozenset(i for i,((a,j),(b,k))in enumerate(A)if J[a]!=j or J[b]!=k)for J in it.product(range(4),repeat=3)}
 Qs=[]
 for h in range(3):
    U=[]
    for n in range(16):
        S=[R[h][i][0]for i in range(4)if n>>i&1]
        M=sp.Matrix(S)if S else sp.zeros(0,d0[h]);W=M.nullspace()
        Z=co.defaultdict(list)
        for k,r in enumerate(W):
            for i,z in enumerate(r):
                if z:Z[i].append((k,Q(z)))
        U.append(Z)
    Qs.append(U)
 def project(Q0,M,h):
    R=co.defaultdict(Q)
    for t,c in Q0.items():
        for j,v in M[t[h]]:R[(*t[:h],j,*t[h+1:])]+=c*v
    return {t:c for t,c in R.items()if c}
 E={}
 for moves in it.product(range(3),repeat=len(A)):
    K=[0,0,0];J=[]
    for e,(v,w) in enumerate(zip(moves,A)):
        if v:
            h,i=w[v-1];K[h]|=1<<i;J.append(e)
    E[tuple(K)]=frozenset(J)
 live=set(profiles);W=[];C=co.Counter();B=[]
 for K,J in sorted(E.items(),key=lambda z:(-len(z[1]),z[0])):
    if not J:continue
    could=[p for p in live if J<=profiles[p]]
    if not could:continue
    T0=T
    for h,k in enumerate(K):
        if k:T0=project(T0,Qs[h][k],h)
    T0,d=compact(T0);need=14-len(J)
    r=max(d);detail=None;span=[]
    if r<need:
        for i in range(3):
            for p in (1,2,3,4):
                if p>=d[i]or math.comb(d[i],p)*d[(i+1)%3]>3500:continue
                q,m=koszul(T0,d,i,p);r=max(q,r)
                if r>=need:
                    detail=['koszul',i,p,q,m];break
            if r>=need:break
    if r<need:
        r0,detail0=commutator(T0,d,need);r=max(r,r0)
        if r>=need:detail=['commutator',detail0]
    C[len(J),r]+=1
    B.append(dict(masks=K,killed=sorted(J),shape=d,bound=r))
    if r>=need:
        W.append(dict(masks=K,killed=sorted(J),shape=d,bound=r,cert=detail,excludes=could));live.difference_update(could)
        print('new',K, 'killed',len(J), 'rank',r,'excluded',len(could),'live',len(live),flush=True)
 with Path('FMM-A1381-odd-saturation-joint-character-quotients-result.json').open('x')as file:
    json.dump(dict(edges=A,listed=B,rejections=W,remaining=sorted(live),hist=[[list(z),v]for z,v in C.items()]),file,indent=2)
 print('remaining',len(live),'totals',dict(C),flush=True)
if __name__=='__main__':main()
