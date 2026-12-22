"""Triangular coupled quotient frames, with variable rank-two rebase within repeated left rays."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1330_width10_full_two_block_quotient_lift import canonical,factors,grid,fh,sparse
from fmm_a1329_width10_paired_frame_lift import lin_solve,search
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
def canonical1(args,t,s):
    R=factors(*args)
    B=[R[4],R[5]];D=[x0 for x0 in R[:4]]
    if s==0:
        X=sp.Matrix([[1,t],[0,1]])
    else:
        X=sp.Matrix([[1,0],[t,1]])
    A,B0=sp.Matrix.hstack(*(u for u,v in B)),sp.Matrix.vstack(*(v for u,v in B))
    A=A*X;B0=X.inv()*B0
    D.extend((A[:,i],B0[i,:])for i in range(2))
    return D
def whole_context():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    M=[sp.zeros(7)for _ in range(7)]
    for (h,a,b),c in H['compact_tensor']:M[h][a,b]=sp.Rational(c)
    T,G,FP,PP,V,O=canonical(M)
    return M,T,G,FP,PP,V,O
def build(D,O):
    U=[coordinate_target([fh(u*v)for u,v in D],fh(T))for T in O]
    assert all(x is not None for x in U)
    G=co.defaultdict(list)
    for i,(u,v)in enumerate(D):
        a,b=sparse(u),sparse(v);scalar=a[min(a)]
        a0=[(k,v/scalar)for k,v in sorted(a.items())]
        c={k:scalar*x[i]for k,x in enumerate(U)if i in x}
        G[tuple(a0)].append((c,b))
    return list(G.items())
def spectrum(G):
    B=[];E=[]
    for A,L in G:
        Z={}
        for c,v in L:m.add(Z,outer(c,v),1)
        B.append(Z)
        if len(L)==2:
            (a,b),(c,d)=L
            K=outer(a,b);m.add(K,outer(c,d),-1)
            E.append([K,outer(a,d),outer(c,b)])
    return B,E
def fast_lin(V,B,E):
    for j in range(3):
        c={i:Q(Q0[j,j])for i,Q0 in enumerate(V)if Q0[j,j]}
        W={36*i+k:Q(Q0[j,3+k])for i,Q0 in enumerate(V)for k in range(4)if Q0[j,3+k]}
        P=pivots([*B,*(outer(c,{k:Q(1)})for k in range(4))])
        W=residue(W,P);R=[residue(e,P)for A in E for e in A]
        if residue(W,pivots(R)):return False
    return True
def integrate(G,S):
    R=[];rr=0
    for A,L in G:
        if len(L)==1:
            c,v=L[0];R.append((dict(A),c,v));continue
        (a,b),(c,d)=L
        (u,v,w),q=S[rr];rr+=1
        for sign in (-1,1):
            P=[[Q(1,2)*(1+sign*u/q),Q(1,2)*sign*v/q],[Q(1,2)*sign*w/q,Q(1,2)*(1-sign*u/q)]]
            K=matrix_decomp({j:{i:t for i,t in enumerate(W)if t}for j,W in enumerate(P)})
            assert len(K)==1
            X,Y=K[0];B={};C={}
            for i,c0 in X.items():m.add(B,[a,c][i],c0)
            for i,c0 in Y.items():m.add(C,[b,d][i],c0)
            R.append((dict(A),B,C))
    return R
def lift(M,T,G,FP,PP,V,R):
    Z=[outer(c,v)for a,c,v in R];W=[];I=[]
    for j in range(3):
        c={i:Q(Q0[j,j])for i,Q0 in enumerate(V)if Q0[j,j]};I.append(c)
        b={36*i+k:Q(Q0[j,3+k])for i,Q0 in enumerate(V)for k in range(4)if Q0[j,3+k]}
        S=coordinate_target([*Z,*(outer(c,{k:Q(1)})for k in range(4))],b)
        if S is None:return
        W.append(S)
    L=[]
    for i,(u,c,v)in enumerate(R):
        A=sp.Matrix([*[sp.Rational(z.get(i,0))for z in W],*[sp.Rational(u.get(k,0))for k in range(4)]])
        B=sp.Matrix([[0,0,0,*[sp.Rational(v.get(k,0))for k in range(4)]]])
        L.append((c,G*FP.inv()*A,B*PP.inv()*G.inv()*T))
    for j,c in enumerate(I):
        A=sp.eye(7)[:,j];B=sp.zeros(1,7);B[0,j]=1
        for k in range(4):B[0,3+k]=sp.Rational(W[j].get(len(R)+k,0))
        L.append((c,G*FP.inv()*A,B*PP.inv()*G.inv()*T))
    for i,F in enumerate(M):
        assert F==sum((sp.Rational(c.get(i,0))*u*v for c,u,v in L),sp.zeros(7))
    return L
def main():
    M,T,G,FP,PP,V,O=whole_context();C=co.Counter();witness=[]
    for s in (0,1):
        for t in (Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)):
            for args in grid():
                Q0=build(canonical1(args,t,s),O)
                d=tuple(sorted(map(lambda z:len(z[1]),Q0)))
                if max(d)>2:continue
                B,E=spectrum(Q0);C[str((s,t,'considered'))]+=1
                if not fast_lin(V,B,E):continue
                Z,failed=lin_solve(V,None,B,E)
                assert Z is not None
                print('linear candidate',s,t,args,'branches',len(E),'free',Z[-1],flush=True)
                if len(E)!=2:continue
                for X,Y in search(Z[0],Z[-1]):
                    L=lift(M,T,G,FP,PP,V,integrate(Q0,X))
                    if L:
                        A=dict(mode=0,params=[s,str(t),list(map(str,args))],terms=len(L),
                            factors=[[[[i,str(x)]for i,x in c.items()],[[i,str(x)]for i,x in enumerate(u)if x],[[i,str(x)]for i,x in enumerate(v)if x]]for c,u,v in L])
                        with Path('FMM-A1331-width10-exact-9-compact.json').open('x')as file:json.dump(A,file)
                        raise SystemExit('verified compact rank 9')
    print(C,flush=True)
    with Path('FMM-A1331-width10-triangular-frame-lift-result.json').open('x')as file:json.dump(dict(counts=C,witness=witness),file)
if __name__=='__main__':main()
