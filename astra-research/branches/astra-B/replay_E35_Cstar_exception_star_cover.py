"""Exceptional-star minimum half cover, exact physical E35 replay."""
import argparse,gzip,json
from collections import defaultdict
from pathlib import Path
from itertools import product,permutations,combinations
from fractions import Fraction as F
from sympy import Matrix
from complete_fmm_crop import rows
from compile_E35_punctured_band_cost import substitute
from E35_logical_potential_exact import directions
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace,construct,ROOT
from E35_even_gauge_control_materialize import basis
from E35_odd_triangle_star_potential_materialize import verify
from E35_logical_potential_merge_search import compressed
from install_E51_column_aggregate import normalize,load,read
from replay_E35_Cstar_nonlocal_bulk_physical import lin,term,update_edge
from E35_masked_pair_gram_probe import apply
from scout_projected_noncommon_pair_kernels import pair

def raw(d,m,offset,half):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));S=tuple(S);V=tuple(range(offset,offset+m));x=V[-1]
    assert 0 not in V and d-1 not in V and max(V)<d and half==(0,)
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    R=[Matrix.vstack(*(a0(P,k,i)+a0(P,k,d+1+i)for i in V))for k in range(3)]
    C=[Matrix.vstack(*(a0(Q,k,i)-a0(Q,k,d+1+i)for i in V))for k in range(3)]
    selected=({m-1},set(range(m-1)),set(range(m)))
    def direct(R,C,k,active):
        n=R.cols;Q0=[None]*n
        for i in sorted(active):
            u=a0(Q,k,V[i]).T
            assert R*u == Matrix.eye(m)[:,i]*(R*u)[i]
            Q0[i]=u/(R*u)[i]
        assert not any(R*C.T)
        for i in range(m):Q0[m+i]=C[i,:].T
        Pref=[u for u in Q0 if u is not None]
        for j in range(m):
            if Q0[j] is not None:continue
            u,z=R.gauss_jordan_solve(Matrix.eye(m)[:,j]);Q0[j]=u.subs(dict.fromkeys(z,0));Pref.append(Q0[j])
        for j in range(2*m,n):
            for u in R.nullspace():
                if Matrix.hstack(*Pref,u).rank()>len(Pref):Q0[j]=u;Pref.append(u);break
        assert all(u is not None for u in Q0)
        G=Matrix.hstack(*Q0);assert R*G==Matrix.eye(m).row_join(Matrix.zeros(m,n-m))
        return G
    G=[direct(U,W,k,X)for k,(U,W,X)in enumerate(zip(R,C,selected,strict=True))];H=[T.inv().T for T in G]
    def sp(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
    G,H=list(map(sp,G)),list(map(sp,H))
    K=set(range(m));J=set(range(m,2*m));M=[{a*S[(k+1)%3]+b for a in K for b in J}for k in range(3)]
    M[0].update(a*S[1]+b for a,b in product(range(m-1),repeat=2))
    M[1].update((m-1)*S[2]+b for b in range(m))
    M[2].update(a*S[0]+m-1 for a in range(m))
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A);index={g:j for j,g in enumerate(tags)}
    A=[];Y=[]
    for k in range(3):
        j=(k+1)%3
        X=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))]
        T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V)
        f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],X);r=rows(f)
        if k==2:
            sg=[()for _ in range(2*d)]
            for i in V:
                if i!=x:sg[d+i]=tuple(sorted(r(OO[index['edge',(i,x),7]]).items()))
            T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V,ghost=(2*d,directions(d),'coherent'))
            f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],[*X,*sg]);r=rows(f)
        A.append([r(t)for t in OO[:len(tags)]])
        Y.append({g:r(t)for g,t in zip(Z,OO[len(tags):],strict=True)})
        for i,j in permutations(V,2):
            assert not lin(*[(1,Y[-1][b,i,j])for b in range(4)])
            mh=0 if x not in (i,j)else 1 if i==x else 2
            if k==mh:assert not lin((1,Y[-1][0,i,j]),(1,Y[-1][2,i,j])),(k,i,j)
    U=[];I={}
    for g,Z in zip(tags,zip(*A,strict=True),strict=True):
        R0=term(Z)
        if R0:
            s=normalize(Z[0])[0]*normalize(Z[2])[0];I[g]=len(U),s;U.append(R0)
    return S,V,M,U,I,Y

def run(d,m,offset=1,inner_lita=False,nhalf=1):
    half=tuple(range(nhalf));assert nhalf in (1,2)
    S,V,M,U,I,Y=raw(d,m,offset,half);E=tuple(permutations(V,2))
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
    oldstem='x'.join(map(str,S))+f'_m{len(B)}_Q_B-E35-EXCEPTION-STAR-COVER-LOCAL-FACE-COMPRESSED-m{m}-a{offset}-h{nhalf}'
    old=verify(S,B,oldstem,M)
    core=[];rc=0
    if inner_lita:
        assert m>=8 and m%2==0
        L=construct.square(construct.read_lita(ROOT/'.local/ref/lita.py'),m);rc=L.rank
        p0=Path(f'{m}x{m}x{m}_m{rc}_Q_B-CSTAR-HALF-COLOUR-INNER-LITA.txt.gz')
        if not p0.exists():L.write(p0)
        with gzip.open(p0,'rt')as f:S0,n=load(f);T=list(map(read,f));assert S0==(m,m,m) and n==rc
        for f0 in (d0,):
            K=[tuple(f0(a,i,j)if i!=j else {}for i,j in product(V,repeat=2))for a in range(3)]
            for w,Z in T:
                A=term(tuple(lin(*[(c,W[i])for i,c in Y0])for W,Y0 in zip(K,Z,strict=True)),w)
                if A:core.append(A)
    else:
        for i,j,k in permutations(V,3):
            for f0 in (d0,):
                R=term((f0(0,i,j),f0(1,j,k),f0(2,k,i)))
                if R:core.append(R)
    updates={};reb=[];lost=[];x=V[-1]
    for i,j in E:
        N=tuple(k for k in V if k!=i and k!=j)
        half=(0 if x not in (i,j)else 1 if i==x else 2,)
        attach=2 # remaining B incoming is nonzero on every ordinary arc
        for a in range(3):
            b,c=(a+1)%3,(a+2)%3
            PP,PQ=p(a,i,j),p(b,i,j);D0,D1=d0(a,i,j),d0(b,i,j)
            O=lin(*[(1,d0(c,j,k))for k in N])
            F0=lin(*[(1,p(c,k,i))for k in N],(len(N) if a==attach else 0,d0(c,i,j)))
            Z=[{}, {}, {}];Z[a],Z[b],Z[c]=PP,PQ,O
            t=term(Z)
            if t:reb.append(t)
            Z[a],Z[b],Z[c]=D0,D1,F0
            t=term(Z)
            if t:reb.append(t)
            if b in half:continue
            for k,outc,inc in ((8,1,2),(0,3,3)):
                k0=3*(k//3)+(k-a)%3;idx=I.get(('edge',(i,j),k0))
                R=lin(*[(-1,y(c,outc,j,z))for z in N],*[(-1,y(c,inc,z,i))for z in N])
                if not R:continue
                if idx is not None:
                    updates[idx[0]]=update_edge(U[idx[0]],(a,b),D0,PQ,R)
                else:
                    Z[a],Z[b],Z[c]=D0,PQ,R;t=term(Z)
                    if t:reb.append(t)
                    lost.append((a,(i,j),k0))
    rem={I[z][0]for z in bad if z in I};assert not rem&updates.keys()
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in rem];X=[R for R in X if R];V0=[*X,*core,*reb];P0,compression=compressed(V0)
    stem='x'.join(map(str,S))+f'_m{len(P0)}_Q_B-E35-EXCEPTION-STAR-COVER-NONLOCAL-m{m}-a{offset}-h{nhalf}'+('-LITA-inner'if inner_lita else '')
    out=verify(S,P0,stem,M)
    J=dict(shape=S,native_unmerged=len(U),baseline_uncompressed=len(baseline),baseline=len(B),precompression=len(V0),rank=len(P0),both_compressions=[bc,compression],removed_angular=len(rem),orientation_count=len(rel),directed_edge_count=len(E),edge_updates=len(updates),additional_rebates=len(reb),recipient_unavailable=lost,core_inner_rank=rc,actual_core=len(core),archive=out,baseline_physical=old,scope='same three physical masked tensors, same exact common-leg compressor; no unmasked claim')
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('recipient_unavailable','baseline_physical','archive')},flush=True)
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('d',type=int);P.add_argument('m',type=int);P.add_argument('--offset',type=int,default=1);P.add_argument('--inner-lita',action='store_true');P.add_argument('--half',type=int,default=1);q=P.parse_args()
    run(q.d,q.m,q.offset,q.inner_lita,q.half)
