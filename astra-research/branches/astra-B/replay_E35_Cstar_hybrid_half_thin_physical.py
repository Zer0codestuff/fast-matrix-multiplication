"""Exact replay of one A half-colour and one C triangular-colour mask."""
import argparse,gzip,json
from collections import defaultdict
from pathlib import Path
from itertools import product,permutations,combinations
from fractions import Fraction as F
from sympy import Matrix
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace,construct,ROOT
from E35_even_gauge_control_materialize import basis
from E35_odd_triangle_star_potential_materialize import verify
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import normalize,load,read
from replay_E35_Cstar_nonlocal_bulk_physical import lin,term,update_edge
from E35_masked_pair_gram_probe import apply
from scout_projected_noncommon_pair_kernels import pair

def raw(d,m,offset):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));S=tuple(S);V=tuple(range(offset,offset+m))
    assert 0 not in V and d-1 not in V and max(V)<d
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    RA=Matrix.vstack(*(a0(P,0,i)+a0(P,0,d+1+i)for i in V))
    RC=Matrix.vstack(*(a0(P,2,i)+a0(P,2,d+1+i)for i in V))
    TC=Matrix.vstack(*(a0(Q,0,i)-a0(Q,0,d+1+i)for i in V))
    WA=Matrix.vstack(*(a0(Q,1,(d+1)*c+i)for i in V for c in (0,1)))
    assert not any(RA*TC.T)
    K=set(range(m));J=set(range(m,2*m));G=[basis(RA,TC,K,J),basis(Matrix.zeros(0,S[1]),WA,set(),set(range(2*m))),basis(RC,Matrix.zeros(0,S[2]),K,set())];H=[T.inv().T for T in G]
    M=[{a*S[1]+b for a in K for b in range(2*m)},set(),{a*S[0]+b for a in K for b in J}]
    def sp(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
    G,H=list(map(sp,G)),list(map(sp,H))
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    A=[];Y=[]
    for k in range(3):
        j=(k+1)%3
        X=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))]
        T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V)
        f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],X);r=rows(f);A.append([r(t)for t in OO[:len(tags)]])
        Y.append({g:r(t)for g,t in zip(Z,OO[len(tags):],strict=True)})
        for i,j in permutations(V,2):
            if k in (0,2):assert not lin(*[(1,Y[-1][b,i,j])for b in range(4)])
            if k==0:
                assert not lin((1,Y[-1][0,i,j]),(1,Y[-1][2,i,j]))
                assert not lin((1,Y[-1][1,i,j]),(1,Y[-1][3,i,j]))
    U=[];I={}
    for g,Z in zip(tags,zip(*A,strict=True),strict=True):
        R0=term(Z)
        if R0:
            s=normalize(Z[0])[0]*normalize(Z[2])[0];I[g]=len(U),s;U.append(R0)
    return S,V,M,U,I,Y

def run(d,m,offset=1,inner_lita=False):
    from certify_E35_Cstar_hybrid_colour import valid_formulas
    S,V,M,U,I,Y=raw(d,m,offset);E=tuple(permutations(V,2))
    def y(a,k,i,j):return Y[a][k,i,j]
    def p(a,i,j):return lin((1,y(a,0,i,j)),(1,y(a,2,i,j)))
    def d0(a,i,j):return lin((1,y(a,0,i,j)),(1,y(a,1,i,j)))
    # Neither physical chart has changed between the two runs.
    rel=[];bad=set()
    for Z in combinations(V,3):
      for W in (Z,Z[::-1]):
        A=[(('cube',W,0),-1),(('cube',W,1),-1)]
        for t in range(3):
            C0=W[t:]+W[:t]
            A.extend((('tri',C0,b),1)for b in (0,1))
        bad.update(g for g,q in A)
        E0=[(I[g][0],I[g][1]*q)for g,q in A if g in I]
        R=defaultdict(F)
        for j,c in E0:
            for k,v in pair(U[j][1],1).items():R[k]+=c*v
        assert not any(R.values()) and E0
        j,x=E0[0];rel.append((j,tuple((i,-v/x)for i,v in E0[1:])))
    baseline=apply(U,1,rel);B,bc=compressed(baseline)
    oldstem='x'.join(map(str,S))+f'_m{len(B)}_Q_B-E35-HYBRID-HALF-THIN-LOCAL-FACE-COMPRESSED-m{m}-a{offset}'
    old=verify(S,B,oldstem,M)
    core=[];rc=0
    if inner_lita:
        assert m>=8 and m%2==0
        L=construct.square(construct.read_lita(ROOT/'.local/ref/lita.py'),m);rc=L.rank
        p0=Path(f'{m}x{m}x{m}_m{rc}_Q_B-CSTAR-HALF-COLOUR-INNER-LITA.txt.gz')
        if not p0.exists():L.write(p0)
        with gzip.open(p0,'rt')as f:S0,n=load(f);T=list(map(read,f));assert S0==(m,m,m) and n==rc
        for c in range(2):
            K=[tuple(f0(i,j)if i!=j else {}for i,j in product(V,repeat=2))for f0 in (lambda i,j:y(0,c,i,j),lambda i,j:lin((1,y(1,2*c,i,j)),(1,y(1,2*c+1,i,j))),lambda i,j:d0(2,i,j))]
            for w,Z in T:
                A=term(tuple(lin(*[(c,W[i])for i,c in Y0])for W,Y0 in zip(K,Z,strict=True)),w*(-1)**c)
                if A:core.append(A)
    else:
        for i,j,k in permutations(V,3):
            for b in range(2):
                R=term((y(0,b,i,j),lin((1,y(1,2*b,j,k)),(1,y(1,2*b+1,j,k))),d0(2,k,i)),(-1)**b)
                if R:core.append(R)
    updates={};reb=[];lost=[]
    G,Q0,W0,_=valid_formulas();Z0=[*G,*Q0];same={(j,c):F(w)for j,c,w in W0}
    def v(a,X,i,j):return lin(*[(q,y(a,b,i,j))for b,q in X.items()])
    for i,j in E:
        N=tuple(k for k in V if k!=i and k!=j)
        for t,(a,u,x,g,h)in enumerate(Z0):
            b,c=(a+1)%3,(a+2)%3
            U0=v(a,u,i,j);V0=v(b,x,i,j)
            W=lin(*[(1,v(c,g,j,z))for z in N],*[(1,v(c,h,z,i))for z in N],*[(len(N)*w,y(c,k,i,j))for (q,k),w in same.items()if q==t])
            if not (U0 and V0 and W):continue
            if t<4:
                sk=(8,0,7,2)[t];idx=I.get(('edge',(i,j),sk))
                if idx is not None:
                    updates[idx[0]]=update_edge(U[idx[0]],(a,b),U0,V0,W)
                    continue
                lost.append((a,(i,j),sk))
            Z=[{}, {}, {}];Z[a],Z[b],Z[c]=U0,V0,W
            R=term(Z)
            if R:reb.append(R)
    rem={I[z][0]for z in bad if z in I};assert not rem&updates.keys()
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in rem];X=[R for R in X if R];V0=[*X,*core,*reb];P0,compression=compressed(V0)
    stem='x'.join(map(str,S))+f'_m{len(P0)}_Q_B-E35-HYBRID-HALF-THIN-NONLOCAL-m{m}-a{offset}'+('-LITA-inner'if inner_lita else '')
    out=verify(S,P0,stem,M)
    J=dict(shape=S,native_unmerged=len(U),baseline_uncompressed=len(baseline),baseline=len(B),precompression=len(V0),rank=len(P0),both_compressions=[bc,compression],removed_angular=len(rem),orientation_count=len(rel),directed_edge_count=len(E),edge_updates=len(updates),additional_rebates=len(reb),recipient_unavailable=lost,core_inner_rank=rc,actual_core=len(core),archive=out,baseline_physical=old,scope='same three physical masked tensors, same exact common-leg compressor; no unmasked claim')
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('recipient_unavailable','baseline_physical','archive')},flush=True)
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('d',type=int);P.add_argument('m',type=int);P.add_argument('--offset',type=int,default=1);P.add_argument('--inner-lita',action='store_true');q=P.parse_args()
    run(q.d,q.m,q.offset,q.inner_lita)
