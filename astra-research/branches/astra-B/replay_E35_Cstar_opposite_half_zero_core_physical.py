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

def raw(d,m,offset,narrowC=False,narrowA=False,two=False,bmode=0,arcs=None,geometry_only=False,extra_C=None,return_aux=False):
    assert not narrowA or two
    if arcs is not None:assert bmode==3 and not narrowA and not narrowC
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1) if two else (0,));S=tuple(S);V=tuple(range(offset,offset+m))
    assert 0 not in V and d-1 not in V and max(V)<d
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    RA=Matrix.vstack(*(a0(P,0,i)+a0(P,0,d+1+i)for i in V))
    RC=Matrix.vstack(*[a0(P,2,c+i)for i in V for c in (0,d+1)])
    TC=Matrix.vstack(*(a0(Q,0,i)-a0(Q,0,d+1+i)for i in V))
    WA=Matrix.vstack(*(a0(Q,1,(d+1)*c+i)for i in V for c in (0,1)))
    if narrowA:
        U0=[WA[2*k,:]for k in range(m)];U1=[WA[2*k+1,:]for k in range(m)]
        WA=Matrix.vstack(*[a-b for a,b in zip(U0,U1,strict=True)],*[u-U0[0]for u in U0[1:]])
    if narrowC:
        U0=[RC[2*k,:]for k in range(m)];U1=[RC[2*k+1,:]for k in range(m)]
        RC=Matrix.vstack(*[a+b for a,b in zip(U0,U1,strict=True)],*[u-U0[0]for u in U0[1:]])
    assert not any(RA*TC.T)
    K=set(range(m));J=set(range(m,2*m));X0=set(range(WA.rows));X1=set(range(RC.rows))
    assert WA.rank()==len(X0) and RC.rank()==len(X1)
    if bmode:
        RB=Matrix.vstack(*[a0(P,1,i)+a0(P,1,d+1+i)for i in V])
        if bmode==3:
            assert not narrowA and not narrowC
            WB=Matrix.vstack(*[a0(Q,2,i)-a0(Q,2,d+1+i)for i in V],*[a0(Q,2,i)for i in V])
            RB=Matrix.vstack(RB,*[a0(P,1,i)-a0(P,1,V[0])for i in V[1:]])
            RWA=RB*WA.T;assert RWA.rank()==2*m-1
            X=[WA.T*RWA.gauss_jordan_solve(Matrix.eye(2*m-1)[:,j])[0].subs(dict.fromkeys(RWA.gauss_jordan_solve(Matrix.eye(2*m-1)[:,j])[1],0))for j in range(2*m-1)]
            WA=Matrix.hstack(*X,WA.T*RWA.nullspace()[0]).T
            assert RB*WA.T==Matrix.eye(2*m-1).row_join(Matrix.zeros(2*m-1,1))
        else:
            WB=Matrix.vstack(*[a0(Q,2,(d+1)*c+i) for i in V for c in range(bmode)])
        r0=(RB*WA.T).rank()
        B0=set(range(r0))|set(range(len(X0),len(X0)+RB.rows-r0))
        c0=(RC*WB.T).rank();B1=set(range(c0))|set(range(len(X1),len(X1)+WB.rows-c0))
    else:
        RB,WB=Matrix.zeros(0,S[1]),Matrix.zeros(0,S[2]);B0=B1=set()
    G=[basis(RA,TC,K,J),basis(RB,WA,B0,X0),basis(RC,WB,X1,B1)];H=[T.inv().T for T in G]
    if bmode==3:
        assert RB*G[1]==Matrix.eye(2*m-1).row_join(Matrix.zeros(2*m-1,S[1]-2*m+1))
        assert G[2][:,:2*m]==WB.T and B1==set(range(2*m))
        MH={a*S[2]+b for a in range(m)for b in B1}|{a*S[2]+b for a in range(m,2*m-1)for b in range(m)}
    else:MH={a*S[2]+b for a in B0 for b in B1}
    M=[{a*S[1]+b for a in K for b in X0},MH,{a*S[0]+b for a in X1 for b in J}]
    if arcs is not None:
        M=[set(),set(),set()]
        def insert(k,A,B):
            h=(k+1)%3;U=A*G[k];W=B*H[h]
            for i,u in enumerate(U):
                if u:
                    for j,v in enumerate(W):
                        if v:M[k].add(i*S[h]+j)
        for i,j in arcs:
            p0,p1=[a0(P,0,c+i) for c in (0,d+1)]
            a1,b1=[a0(Q,1,(d+1)*c+j) for c in (0,1)]
            insert(0,p0+p1,a1);insert(0,p0+p1,b1)
            p2,q2=[a0(P,2,c+i)for c in (0,d+1)]
            a0_,b0_=[a0(Q,0,c+j)for c in (0,d+1)]
            insert(2,p2,a0_-b0_);insert(2,q2,a0_-b0_)
            rr,ss=[a0(P,1,c+i)for c in (0,d+1)]
            rr0,ss0=[a0(P,1,c+j)for c in (0,d+1)]
            aa,bb=[a0(Q,2,(d+1)*c+j) for c in (0,1)]
            insert(1,rr+ss,aa);insert(1,rr+ss,bb)
            insert(1,rr0+ss0,bb);insert(1,rr-rr0,aa-bb)
    def sp(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
    G,H=list(map(sp,G)),list(map(sp,H))
    if geometry_only:return S,M,G,H
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    A=[];Y=[];derivatives=None
    for k in range(3):
        j=(k+1)%3
        X=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))]
        T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V)
        f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],X);r=rows(f)
        if k==2 or (k==0 and narrowA):
            V0={g:r(t)for g,t in zip(Z,OO[len(tags):],strict=True)}
            sg=[()for _ in range(2*d)]
            for j0 in V:
                candidates=[i for i in V if i!=j0 and (arcs is None or (i,j0)in arcs)]
                if not candidates:continue
                i0=candidates[0]
                c=(lin((-1,V0[0,i0,j0]),(-1,V0[1,i0,j0])) if k==2 else lin((1,V0[0,j0,i0]),(1,V0[2,j0,i0])))
                sg[d+j0]=tuple(sorted(c.items()))
            if k==2 and extra_C:
                assert all(j not in V for j in extra_C)
                for col,u in extra_C.items():sg[d+col]=tuple(u.items())
            T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V,ghost=(2*d,directions(d),'coherent'))
            if k==2 and return_aux:
                w=rows(T);base=S[k]*S[j]
                derivatives=[{q-base-d:u for q,u in w(z).items()if base+d<=q and q-base-d not in V}for z in O]
            f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],[*X,*sg]);r=rows(f)
        A.append([r(t)for t in OO[:len(tags)]])
        Y.append({g:r(t)for g,t in zip(Z,OO[len(tags):],strict=True)})
        for i,j0 in (permutations(V,2) if arcs is None else arcs):
            if k==0:
                assert not lin((1,Y[-1][0,i,j0]),(1,Y[-1][2,i,j0]))
                assert not lin((1,Y[-1][1,i,j0]),(1,Y[-1][3,i,j0]))
            if k==1 and bmode:
                assert not lin((1,Y[-1][0,i,j0]),(1,Y[-1][2,i,j0]))
                if bmode>=2:assert not lin((1,Y[-1][1,i,j0]),(1,Y[-1][3,i,j0]))
                if bmode==3:assert not lin((1,Y[-1][0,i,j0]),(1,Y[-1][1,i,j0]))
            if k==2:
                assert not lin((1,Y[-1][0,i,j0]),(1,Y[-1][1,i,j0]))
                assert not lin((1,Y[-1][2,i,j0]),(1,Y[-1][3,i,j0]))
    U=[];I={}
    for g,Z in zip(tags,zip(*A,strict=True),strict=True):
        R0=term(Z)
        if R0:
            s=normalize(Z[0])[0]*normalize(Z[2])[0];I[g]=len(U),s;U.append(R0)
    return (S,V,M,U,I,Y,tags,A,derivatives) if return_aux else (S,V,M,U,I,Y)

def raw_even(d,m,offset):
    n=2*d;S=(n,n,n);V=tuple(range(offset,offset+m))
    assert 0 not in V and d-1 not in V and max(V)<d
    K=set(range(m));J=set(range(m,2*m));K2=set(range(2*m))
    M=[{a*n+b for a in K for b in K2},set(),{a*n+b for a in K2 for b in J}]
    I0=Matrix.eye(n)
    RA=Matrix.vstack(*[I0[i,:]+I0[d+i,:]for i in V]);TC=Matrix.vstack(*[I0[i,:]-I0[d+i,:]for i in V]);assert not any(RA*TC.T)
    WA=Matrix.vstack(*[I0[i+c,:]for i in V for c in (0,d)]);RC=WA
    GG=[basis(RA,TC,K,J),basis(Matrix.zeros(0,n),WA,set(),K2),basis(RC,Matrix.zeros(0,n),K2,set())]
    HH=[G.inv().T for G in GG]
    def sp(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
    G,H=list(map(sp,GG)),list(map(sp,HH))
    X=[[tuple((a*n+b,u*v)for a,u in G[k][i]for b,v in H[(k+1)%3][j]if a*n+b not in M[k])for i,j in product(range(n),repeat=2)]for k in range(3)]
    mod=construct.read_lita(ROOT/'.local/ref/lita.py');l=mod._Lift(n);y=l.entry
    def transform(A,k):
        Z=defaultdict(F)
        for i,v in A.numerators.items():
            w=F(v,A.denominator)
            for j,u in X[k][i]:Z[j]+=w*u
        return {i:v for i,v in Z.items()if v}
    Y0=[{(b,i,j):transform(y(b,i,j),k)for i,j in permutations(V,2)for b in range(4)}for k in range(3)]
    for i,j in permutations(V,2):
        for k,r,t in ((0,0,2),(0,1,3),(2,0,1),(2,2,3)):assert not lin((1,Y0[k][r,i,j]),(1,Y0[k][t,i,j]))
    tag=[]
    for T in combinations(range(d+1),3):
        for i,j,k in permutations(T):
            for b in (0,1):
                if i<j<k or i>j>k:tag.append(('cube',(i,j,k),b))
                tag.append(('tri',(i,j,k),b))
    for T in combinations(range(d),2):
        for i,j in (T,T[::-1]):
            pi=y(1,i,j)+y(2,j,i)-l.g
            tag.extend(('edge',(i,j),k)for k in range(12)if pi or k not in (3,4,5,9,10,11))
    terms=mod._triangles(l);ed=mod._ordinary_edges(l);base=[*terms,*ed];assert len(base)==len(tag)
    Q0=[*mod._boundary_edges(l),*mod._center(l)];tag.extend(('other',(i,),0)for i in range(len(Q0)))
    U=[];I={}
    for g,V0 in zip(tag,[*base,*Q0],strict=True):
        Z=tuple(transform(v,k)for k,v in enumerate(V0));R=term(Z)
        if R:
            I[g]=len(U),normalize(Z[0])[0]*normalize(Z[2])[0];U.append(R)
    return S,V,M,U,I,Y0

def run(d,m,offset=1,inner_lita=False,even=False,narrowC=False,narrowA=False,two=False,bmode=0,delete=(),extra_file=None):
    from certify_E35_Cstar_opposite_half_zero_core import valid_formulas
    from hashlib import sha256
    X=set(permutations(range(offset,offset+m),2));assert set(delete)<=X
    phi=tuple(sorted(X-set(delete))) if delete else None
    extra={int(k):{int(i):F(a)for i,a in p}for k,p in json.loads(Path(extra_file).read_bytes())['ghost'].items()}if extra_file else None
    assert not (even and extra)
    S,V,M,U,I,Y=raw_even(d,m,offset) if even else raw(d,m,offset,narrowC,narrowA,two,bmode,phi,extra_C=extra);E=tuple(permutations(V,2)) if phi is None else phi
    Eset=set(E)
    ext=('-thinC'if narrowC else '')+('-thinA'if narrowA else '')+('-two-defect'if two else '')+(f'-B{bmode}'if bmode else '')+('-arc-'+sha256(repr(phi).encode()).hexdigest()[:9]if phi is not None else '')+('-extraC'+sha256(repr(extra).encode()).hexdigest()[:9]if extra else '')
    def y(a,k,i,j):return Y[a][k,i,j]
    def p(a,i,j):return lin((1,y(a,0,i,j)),(1,y(a,2,i,j)))
    def d0(a,i,j):return lin((1,y(a,0,i,j)),(1,y(a,1,i,j)))
    # Neither physical chart has changed between the two runs.
    rel=[];bad=set()
    for Z in combinations(V,3):
      for W in (Z,Z[::-1]):
        if not all(e in Eset for e in zip(W,W[1:]+W[:1])):continue
        A=[(('cube',W,0),-1),(('cube',W,1),-1)]
        for t in range(3):
            C0=W[t:]+W[:t]
            A.extend((('tri',C0,b),1)for b in (0,1))
        bad.update(g for g,q in A)
        E0=[(I[g][0],I[g][1]*q)for g,q in A if g in I]
        if not E0:continue
        R=defaultdict(F)
        for j,c in E0:
            for k,v in pair(U[j][1],1).items():R[k]+=c*v
        assert not any(R.values()) and E0
        j,x=E0[0];rel.append((j,tuple((i,-v/x)for i,v in E0[1:])))
    baseline=apply(U,1,rel);B,bc=compressed(baseline)
    oldstem='x'.join(map(str,S))+f'_m{len(B)}_Q_B-E35-OPPOSITE-HALF-ZERO-CORE-LOCAL-FACE-COMPRESSED-m{m}-a{offset}'+ext
    old=verify(S,B,oldstem,M)
    updates={};reb=[];lost=[]
    G,Q0,W0,_=valid_formulas();Z0=[*G,*Q0];same={(j,c):F(w)for j,c,w in W0}
    def v(a,X,i,j):return lin(*[(q,y(a,2*b if a==2 else b,i,j))for b,q in X.items()])
    for i,j in (() if phi is not None else E):
        N=tuple(k for k in V if k!=i and k!=j)
        for t,(a,u,x,g,h)in enumerate(Z0):
            b,c=(a+1)%3,(a+2)%3
            U0=v(a,u,i,j);V0=v(b,x,i,j)
            W=lin(*[(1,v(c,g,j,z))for z in N],*[(1,v(c,h,z,i))for z in N],*[(len(N)*w,y(c,2*k if c==2 else k,i,j))for (q,k),w in same.items()if q==t])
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
    if bmode==3:assert not reb and not updates
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in rem];X=[R for R in X if R];V0=[*X,*reb];P0,compression=compressed(V0)
    stem='x'.join(map(str,S))+f'_m{len(P0)}_Q_B-E35-OPPOSITE-HALF-ZERO-CORE-NONLOCAL-m{m}-a{offset}'+('-LITA-inner'if inner_lita else '')+ext
    out=verify(S,P0,stem,M)
    J=dict(shape=S,masks=[sorted(Q)for Q in M],directed_arcs=E,native_unmerged=len(U),baseline_uncompressed=len(baseline),baseline=len(B),precompression=len(V0),rank=len(P0),both_compressions=[bc,compression],removed_angular=len(rem),orientation_count=len(rel),directed_edge_count=len(E),edge_updates=len(updates),additional_rebates=len(reb),recipient_unavailable=lost,core_inner_rank=0,actual_core=0,archive=out,baseline_physical=old,scope='same three physical masked tensors, same exact common-leg compressor; no unmasked claim')
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('recipient_unavailable','baseline_physical','archive')},flush=True)
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('d',type=int);P.add_argument('m',type=int);P.add_argument('--offset',type=int,default=1);P.add_argument('--inner-lita',action='store_true');P.add_argument('--even',action='store_true');P.add_argument('--narrow-C',action='store_true');P.add_argument('--narrow-A',action='store_true');P.add_argument('--two',action='store_true');P.add_argument('--B-band',type=int,choices=(0,1,2,3),default=0);P.add_argument('--delete-arcs',default='');P.add_argument('--extra-C',default=None);q=P.parse_args()
    run(q.d,q.m,q.offset,q.inner_lita,q.even,q.narrow_C,q.narrow_A,q.two,q.B_band,tuple(tuple(map(int,x.split(':')))for x in q.delete_arcs.split(',')if x),q.extra_C)
