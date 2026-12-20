"""Exact replay of opposite half-colours and zero three-distinct-arc core."""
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


def raw_even(d,m,l,offset=1,guard_full=False,adapt=0,geometry_only=False,overlap=0,nested=False,oneblock=False):
    n=2*d;S=(n,n,n);V=tuple(range(offset,offset+m));W=tuple(range(offset+m,offset+m+l));P=set(V);Q=set(W)
    assert 0 not in P|Q and d-1 not in P|Q and max(P|Q)<d
    I=set(range(m));J=set(range(m,2*m));K=set(range(2*m,2*m+2*l));I0=Matrix.eye(n)
    RA=Matrix.vstack(*[I0[i,:]+I0[d+i,:]for i in V]);CA=Matrix.vstack(*[I0[i,:]-I0[d+i,:]for i in V])
    E=Matrix.vstack(*[I0[c+i,:]for i in W for c in (0,d)]);assert not any(RA*CA.T)
    # Explicit V dual shear places rho_i and the C column-offset
    # closing functional on two dedicated diagonal cells.
    X0=[I0[:,i]for i in V]+[I0[:,i]-I0[:,d+i]for i in V]+[I0[:,c+i]for i in W for c in (0,d)]
    take={i+c for i in V+W for c in (0,d)};X0.extend(I0[:,i]for i in range(n)if i not in take)
    G=Matrix.hstack(*X0)
    if adapt:
        # Keep the four physical mask categories literal. Rebase
        # only within the dense W group and its exterior complement.
        P0=Matrix.eye(n)
        Wslots=tuple(2*m+2*i+c for c in (0,1)for i in range(l))
        remaining=tuple(i for i in range(d)if i not in P|Q)
        Rslots=tuple(2*m+2*l+j for j,i in enumerate(remaining))+tuple(2*m+2*l+len(remaining)+j for j,i in enumerate(remaining))
        for U,L in ((Wslots,l),(Rslots,len(remaining))):
            if not L:continue
            R0,_=construct.basis(L)
            for i,j in product(range(2*L),repeat=2):P0[U[i],U[j]]=int(R0[i,j])
        G=G*P0
    H=G.inv().T
    def check_support(A,indices):
        assert not any(A[i,j] for i in range(A.rows)for j in range(A.cols)if j not in indices)
    check_support(RA*G,I);check_support(CA*H,J);check_support(E*G,K);check_support(E*H,K)
    guards=({a*n+b for U in (I,J)for a in U for b in U}if guard_full else {a*n+a for a in I|J})
    M0={a*n+b for a in I for b in K}|{a*n+b for a in K for b in J}|guards|({a*n+b for a in I for b in J}if overlap else set());M=[M0]*3
    if nested:
        assert not overlap
        slots={i:(h,m+h)for h,i in enumerate(V)}|{i:(2*m+2*h,2*m+2*h+1)for h,i in enumerate(W)}
        for h,i in enumerate(V):
            a,b=slots[i]
            M0|={a*n+c for j in (*V[h+1:],*W)for c in slots[j]}
            M0|={c*n+b for j in (*V[h+1:],*W)for c in slots[j]}
    if oneblock:
        assert not (nested or overlap or guard_full)
        M0={a*n+b for a in I for b in J};M=[M0]*3
    sp=lambda X:[tuple((i,int(t))for i,t in enumerate(U)if t)for U in X.tolist()]
    G,H=sp(G),sp(H)
    if geometry_only:return S,V,W,M,G,H
    X=[tuple((a*n+b,u*v)for a,u in G[i]for b,v in H[j]if a*n+b not in M0)for i,j in product(range(n),repeat=2)]
    mod=construct.read_lita(ROOT/'.local/ref/lita.py');l0=mod._Lift(n);y=l0.entry
    from functools import lru_cache
    @lru_cache(maxsize=8192)
    def fromform(U):
        T=defaultdict(int)
        for i,v in U:
            for j,u in X[i]:T[j]+=v*u
        return tuple((k,v)for k,v in T.items()if v)
    def transform(A):
        return {k:F(v,A.denominator)for k,v in fromform(tuple(sorted(A.numerators.items())))}
    Y={(b,i,j):transform(y(b,i,j))for i,j in permutations(V+W,2)for b in range(4)}
    for i,j in permutations(V+W,2):
        pairs=((0,2),(1,3),(0,1),(2,3))if overlap and i in P and j in P else ((0,2),(1,3))if i in P and j in Q else ((0,1),(2,3))if i in Q and j in P else ()
        if nested and i in P and j in P:
            pairs=((0,2),(1,3))if i<j else ((0,1),(2,3))
        if oneblock:
            pairs=()
            if i in P and j in P:assert not lin(*[(1,Y[k,i,j])for k in range(4)]),(i,j)
        for a,b in pairs:assert not lin((1,Y[a,i,j]),(1,Y[b,i,j])),(i,j,a,b)
    tag=[]
    for T in combinations(range(d+1),3):
        for i,j,k in permutations(T):
            for b in (0,1):
                if i<j<k or i>j>k:tag.append(('cube',(i,j,k),b))
                tag.append(('tri',(i,j,k),b))
    for T in combinations(range(d),2):
        for i,j in (T,T[::-1]):
            pi=y(1,i,j)+y(2,j,i)-l0.g
            tag.extend(('edge',(i,j),k)for k in range(12)if pi or k not in (3,4,5,9,10,11))
    terms=mod._triangles(l0);ed=mod._ordinary_edges(l0);base=[*terms,*ed];assert len(base)==len(tag)
    Q0=[*mod._boundary_edges(l0),*mod._center(l0)];tag.extend(('other',(i,),0)for i in range(len(Q0)))
    U=[];I0={}
    for g,V0 in zip(tag,[*base,*Q0],strict=True):
        Z=tuple(transform(v)for v in V0);R=term(Z)
        if R:
            I0[g]=len(U);U.append(R)
    return S,V,W,M,U,I0,Y

def run(d,m,l,guard_full=0,crossfold=1,adapt=0,overlap=0,crown11=0):
    S,V,W,M,U,I,Y=raw_even(d,m,l,guard_full=bool(guard_full),adapt=adapt,overlap=overlap);P,Q=set(V),set(W);Z=tuple(sorted(P|Q));print('raw',S,len(U),list(map(len,M)),flush=True)
    # Match the strongest completed simple local control:
    # common-leg reductions independently on each projected
    # oriented angular face, followed by the same global sweep.
    bad=set();old_faces=[];face_ct=0
    for A in combinations(Z,3):
        if (not (set(A)&P) if overlap else len(set(A)&P)!=1):continue
        for C0 in (A,A[::-1]):
            T=[('cube',C0,b)for b in (0,1)]+[('tri',C0[k:]+C0[:k],b)for k,b in product(range(3),(0,1))]
            X=[I[t]for t in T if t in I];assert not set(X)&bad
            bad.update(X);R,_=compressed([U[x]for x in X]);old_faces.extend(R);face_ct+=1
    R,b0=compressed([X for i,X in enumerate(U)if i not in bad]+old_faces)
    p='x'.join(map(str,S));ext=('-fullguard'if guard_full else '')+('-v5'if crossfold else '-v3')+('-adapt'if adapt else '')+('-overlap'if overlap else '')+('-crown-rational-new'if crown11==2 else '-crown11'if crown11 else '');oldstem=p+f'_m{len(R)}_Q_B-E35-OPPOSITE-BIFLAG-VWW-LOCAL-m{m}-l{l}'+ext
    b=verify(S,R,oldstem,M)
    J=json.loads(Path('B-E35-OPPOSITE-BIFLAG-MIXED-VWW-EXACT-v3.json').read_bytes())['coefficients']
    def lin0(a,U,i,j):
        return lin(*[(F(v),Y[2*int(k)if j in P and (i in Q or overlap)else int(k),i,j])for k,v in U.items()])
    updates={};lost=[];reb=[]
    for i,j in permutations(Z,2):
        if i in P and j in P:continue
        K=0 if i in P else 1 if j in P else 2
        if crossfold and K<2:continue
        N=tuple(k for k in ((V+W if overlap else W)if K<2 else V)if k not in (i,j))
        for a,L0,L1,g,out,inc,same in J[K]:
            b0_,c=(a+1)%3,(a+2)%3
            U0=lin0(a,L0,i,j);V0=lin0(b0_,L1,i,j)
            W0=lin(*[(1,lin0(c,out,j,k))for k in N],*[(1,lin0(c,inc,k,i))for k in N],(len(N),lin0(c,same,i,j)))
            if not (U0 and V0 and W0):continue
            R0=('edge',(i,j),g)
            if R0 in I:
                z=I[R0];assert z not in updates and z not in bad;updates[z]=update_edge(U[z],(a,b0_),U0,V0,W0)
            else:
                Z0=[{}, {}, {}];Z0[a],Z0[b0_],Z0[c]=U0,V0,W0
                T=term(Z0)
                if T:reb.append(T)
                if g is not None:lost.append(R0)
    if crossfold:
        CROWN={(3,int(k)):v for k,v in json.loads(Path('B-E35-CROWN-3-WEIGHTED-11-EXACT.json').read_bytes())['chosen'].items()}if crown11 else {}
        if crown11:
            for q in json.loads(Path('B-E35-CROWN-ARBITRARY-Sl-CONIC-l10-p24-d20.json').read_bytes()):
                CROWN.setdefault((q['l'],q['p']),q)
        if crown11==2:
            for q in json.loads(Path('B-E35-CROWN-WEIGHTED-RATIONAL-RANK3l-PLUS2-d12.json').read_bytes()):
                CROWN.setdefault((q['l'],q['p']),q)
            for q in json.loads(Path('B-E35-CROWN9-WEIGHTED-RATIONAL-RANK29-EXACT.json').read_bytes()):
                CROWN.setdefault((q['l'],q['p']),q)
        for i in V:
            A={j:lin((1,Y[0,i,j]),(1,Y[1,i,j]))for j in W}
            B0={j:lin((1,Y[0,j,i]),(1,Y[2,j,i]))for j in W}
            extra_n=len(V)-1 if overlap else 0;lam=l+extra_n
            if (l,extra_n) in CROWN:
                Q=(*A.values(),*B0.values())
                for w,Z0 in CROWN[l,extra_n]['terms']:
                    Z=lin(*[(F(c),P)for c,P in zip(Z0,Q,strict=True)])
                    T=term([Z]*3,F(w))
                    if T:reb.append(T)
                continue
            if l*(l-1)+(2*l if extra_n else 0)<3*l+(3 if extra_n else 1):
                for j,k in permutations(W,2):
                    T=term([lin((1,A[j]),(1,B0[k]))]*3)
                    if T:reb.append(T)
                if extra_n:
                    for U0 in (*A.values(),*B0.values()):
                        T=term([U0]*3,extra_n)
                        if T:reb.append(T)
                continue
            SA=lin(*[(1,U)for U in A.values()]);SB=lin(*[(1,U)for U in B0.values()])
            for j in W:
                X0=lin((1,A[j]),(F(1,lam),SB));X1=lin((1,B0[j]),(F(1,lam),SA));X2=lin((1,A[j]),(1,B0[j]))
                for z,U0 in ((lam,X0),(lam,X1),(-1,X2)):
                    T=term([U0]*3,z)
                    if T:reb.append(T)
            Y0=lin((1,SA),(1,SB));T=term([Y0]*3,-F(1,lam))
            if T:reb.append(T)
            if extra_n:
                for U0 in (SA,SB):
                    T=term([U0]*3,F(extra_n,lam*lam))
                    if T:reb.append(T)
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in bad];X=[R for R in X if R];V0=[*X,*reb];P0,c0=compressed(V0)
    stem=p+f'_m{len(P0)}_Q_B-E35-OPPOSITE-BIFLAG-VWW-NONLOCAL-m{m}-l{l}'+ext
    out=verify(S,P0,stem,M)
    D=dict(shape=S,V=V,W=W,native_rank=len(U),cut_angles=len(bad),face_count=face_ct,local_tail=len(old_faces),before_compression=len(V0),old_rank=len(R),new_rank=len(P0),folded_cross_moments=bool(crossfold),overlap=bool(overlap),both_compressions=[b0,c0],additional_rebates=len(reb),updated_receivers=len(updates),recipient_unavailable=lost,physical=out,baseline=b,masks=[sorted(Q)for Q in M],scope='same literal cyclic masks, strongest completed common-leg local face baseline plus same global compressor; no unmasked frontier claim')
    # Preserve the local rank from the archived verification,
    # regardless of names used by the repeat loop.
    D['old_rank']=b['verification']['rank']
    Path(stem+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('recipient_unavailable','masks','physical','baseline')},flush=True)
if __name__=='__main__':run(*map(int,__import__('sys').argv[1:]))
