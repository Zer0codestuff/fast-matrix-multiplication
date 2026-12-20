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

def raw_star(d,m,offset,xpos,flag=0):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));S=tuple(S);V=tuple(range(offset,offset+m));x=V[xpos];W=tuple(i for i in V if i!=x)
    assert 0 not in V and d-1 not in V and max(V)<d
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    ra=[a0(P,0,i)+a0(P,0,d+1+i)for i in V];tc=[a0(Q,0,i)-a0(Q,0,d+1+i)for i in V]
    rc=[a0(P,2,c+i)for i in V for c in (0,d+1)]
    wa=[a0(Q,1,(d+1)*c+i)for i in V for c in (0,1)if i!=x]+[a0(Q,1,x)-(a0(Q,1,(d+1)+x)if flag else Matrix.zeros(1,S[1]))]
    bq=a0(P,1,d+1+x)
    rb=[a0(P,1,x)+bq]if flag else [H for j in W for H in (bq+a0(P,1,j),a0(P,1,d+1+j)-bq)]
    wb=[a0(Q,2,(d+1)*c+i)for i in W for c in (0,1)]
    RA,TC,RC,WA,RB,WB=map(lambda z:Matrix.vstack(*z),(ra,tc,rc,wa,rb,wb))
    assert not any(RA*TC.T)
    N=2*(m-1);J=RB*WA.T
    if not flag:
        assert J.rank()==N
        ZZ=[]
        for j in range(N):
            Q0,Z=J.gauss_jordan_solve(Matrix.eye(N)[:,j]);ZZ.append(WA.T*Q0.subs(dict.fromkeys(Z,0)))
        WA=Matrix.hstack(*ZZ,WA.T*J.nullspace()[0]).T
    K=set(range(m));H=set(range(m,2*m));r0=set(range(N));c0=set(range(2*m-1));K2=set(range(2*m))
    rr=({0}if J.rank()==1 else {2*m-1})if flag else r0
    assert (RC*WB.T).rank()==N
    G=[basis(RA,TC,K,H),basis(RB,WA,rr,c0),basis(RC,WB,K2,r0)]
    U=[T.inv().T for T in G]
    assert G[2][:,:N]==WB.T
    if flag:M1={j*S[2]+k for j in rr for k in range(N)}
    else:
        assert RB*G[1]==Matrix.eye(N).row_join(Matrix.zeros(N,S[1]-N))
        M1={j*S[2]+j for j in range(N)}
    M=[{a*S[1]+b for a in K for b in c0},M1,{a*S[0]+b for a in K2 for b in H}]
    def sp(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
    G,H=list(map(sp,G)),list(map(sp,U))
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    A=[];Y=[]
    for k in range(3):
        j=(k+1)%3
        X=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))]
        opts=dict(tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V,gamma_zero=k==1 and not flag)
        T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),**opts)
        f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],X);r=rows(f)
        if k==2:
            V0={g:r(t)for g,t in zip(Z,OO[len(tags):],strict=True)};sg=[()for _ in range(2*d)]
            for j0 in V:
                i0=next(i for i in V if i!=j0)
                c=lin((-1,V0[0,i0,j0]),(-1,V0[1,i0,j0]));sg[d+j0]=tuple(sorted(c.items()))
            T,O,Z=build_map(n,k,S,Fill,P,Q,True,True,set(),**opts,ghost=(2*d,directions(d),'coherent'))
            f,OO=substitute(T,[*O,*Z.values()],S[k]*S[j],[*X,*sg]);r=rows(f)
        A.append([r(t)for t in OO[:len(tags)]])
        Y.append({g:r(t)for g,t in zip(Z,OO[len(tags):],strict=True)})
        for i,j0 in permutations(V,2):
            v=Y[-1]
            if k==0:
                if flag and j0==x:assert not lin(*[(1,v[b,i,j0])for b in range(4)])
                else:
                    assert not lin((1,v[0,i,j0]),(1,v[2,i,j0]))
                    if j0!=x:assert not lin((1,v[1,i,j0]),(1,v[3,i,j0]))
            if k==1 and i==x:
                if flag:
                    assert not lin((1,v[0,i,j0]),(1,v[2,i,j0]))
                    assert not lin((1,v[1,i,j0]),(1,v[3,i,j0]))
                else:assert not (v[2,i,j0]or v[3,i,j0]),(k,i,j0)
            if k==2:
                assert not lin((1,v[0,i,j0]),(1,v[1,i,j0]))
                assert not lin((1,v[2,i,j0]),(1,v[3,i,j0]))
    U=[];I={}
    for g,Z in zip(tags,zip(*A,strict=True),strict=True):
        R0=term(Z)
        if R0:
            s=normalize(Z[0])[0]*normalize(Z[2])[0];I[g]=len(U),s;U.append(R0)
    return S,V,M,U,I,Y,x

def run(d,m,offset,xpos,flag=0):
    from certify_E35_opposite_star_trade import prepare,mode
    S,V,M,U,I,Y,x=raw_star(d,m,offset,xpos,flag);print('exact colour flag',S,list(map(len,M)),len(U),x,flush=True)
    rel=[];bad=set()
    for Z in combinations(V,3):
      for W in (Z,Z[::-1]):
        A=[(('cube',W,0),-1),(('cube',W,1),-1)]
        for t in range(3):
            C0=W[t:]+W[:t];A.extend((('tri',C0,b),1)for b in (0,1))
        bad.update(g for g,q in A)
        E0=[(I[g][0],I[g][1]*q)for g,q in A if g in I]
        R=defaultdict(F)
        for j,c in E0:
            for k,v in pair(U[j][1],1).items():R[k]+=c*v
        if E0 and not any(R.values()):
            j,z=E0[0];rel.append((j,tuple((i,-v/z)for i,v in E0[1:])))
    R=apply(U,1,rel);B,bc=compressed(R)
    pref='x'.join(map(str,S));suf='-u'if flag else ''
    oldstem=pref+f'_m{len(B)}_Q_B-E35-OPPOSITE-SHARP-STAR-LOCAL-m{m}-a{offset}-x{x}'+suf
    old=verify(S,B,oldstem,M)
    J0=json.loads(Path('B-E35-OPPOSITE-STAR-TRADE-EXACT'+suf+'.json').read_bytes())['coefficients']
    def lin0(a,U,i,j):
        return lin(*[(F(v),Y[a][(0,1,3)[int(k)]if a==0 and not flag else 2*int(k)if a==2 else int(k),i,j])for k,v in U.items()])
    updates={};rem={I[g][0]for g in bad if g in I};reb=[];lost=[]
    for i,j in permutations(V,2):
        K=1 if i==x else 2 if j==x else 0
        N=tuple(k for k in V if k!=i and k!=j)
        for a,L0,L1,g,out,inc,same in J0[K]:
            b,c=(a+1)%3,(a+2)%3
            U0=lin0(a,L0,i,j);V0=lin0(b,L1,i,j)
            W=lin(*[(1,lin0(c,out,j,k))for k in N],*[(1,lin0(c,inc,k,i))for k in N],(len(N),lin0(c,same,i,j)))
            if not (U0 and V0 and W):continue
            R0=('edge',(i,j),g)
            if R0 in I:
                z=I[R0][0];assert z not in updates and z not in rem;updates[z]=update_edge(U[z],(a,b),U0,V0,W)
            else:
                Z=[{}, {}, {}];Z[a],Z[b],Z[c]=U0,V0,W
                T=term(Z)
                if T:reb.append(T)
                if g is not None:lost.append(R0)
    X=[updates.get(i,R)for i,R in enumerate(U)if i not in rem];X=[R for R in X if R];V0=[*X,*reb];P0,compression=compressed(V0)
    stem=pref+f'_m{len(P0)}_Q_B-E35-OPPOSITE-SHARP-STAR-NONLOCAL-m{m}-a{offset}-x{x}'+suf
    out=verify(S,P0,stem,M)
    J=dict(shape=S,native_unmerged=len(U),baseline_uncompressed=len(R),baseline=len(B),precompression=len(V0),rank=len(P0),both_compressions=[bc,compression],removed_angular=len(rem),local_face_pivots=len(rel),edge_updates=len(updates),additional_rebates=len(reb),recipient_unavailable=lost,core_inner_rank=0,actual_core=0,mask_counts=list(map(len,M)),masks=[sorted(Q)for Q in M],anchor=x,archive=out,baseline_physical=old,scope='same three physical masked tensors, same exact common-leg compressor; sharp colour trade no unmasked claim')
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('recipient_unavailable','baseline_physical','archive','masks')},flush=True)
if __name__=='__main__':run(*map(int,__import__('sys').argv[1:]))
