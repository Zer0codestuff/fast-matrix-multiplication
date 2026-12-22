"""Guide actual exact pluses/flips by shortest rank-one exposure bridges (not abstract envelope)."""
import itertools as it,json,collections as co,gzip,time,random
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp,shorten,canon
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue

def mul(V,c):return {j:v*c for j,v in V.items()if v*c}
def plus(A,B,h,a,b,c=1,d=1):
    g,r=(h+1)%3,(h+2)%3
    A=[x.copy()for x in A];B=[x.copy()for x in B]
    A[h]=mul(A[h],a);B[h]=mul(B[h],b)
    A[g]=mul(A[g],c);B[g]=mul(B[g],d)
    A[r]=mul(A[r],1/(Q(a)*c));B[r]=mul(B[r],1/(Q(b)*d))
    x=A[h].copy();m.add(x,B[h],-1)
    y=B[g].copy();m.add(y,A[g],-1)
    z=A[r].copy();m.add(z,B[r],1)
    U=A.copy();U[h]=x
    V=A.copy();V[h]=B[h];V[r]=z
    W=B.copy();W[g]=y
    assert all(all(k for k in F)for F in [U,V,W])
    return U,V,W
def flip(A,B,h,t=Q(1)):
    g,r=(h+1)%3,(h+2)%3
    K=dict(m.ray(A[h]));j=next(iter(K))
    assert m.ray(B[h])==m.ray(A[h])
    A=[x.copy()for x in A];B=[x.copy()for x in B]
    A[r]=mul(A[r],A[h][j]);B[r]=mul(B[r],B[h][j])
    A[h]=K;B[h]=K
    m.add(A[r],B[r],t);m.add(B[g],A[g],-t)
    return A,B
def attach_group(S,I,h,target,W):
    assert set(I)
    D=co.defaultdict(dict);k=dict(m.ray(S[I[0]][h]));j=next(iter(k))
    r=next(g for g in range(3)if g not in (h,target))
    for i in I:
        A=S[i];assert dict(m.ray(A[h]))==k
        for p,c in A[target].items():m.add(D[p],A[r],c*A[h][j])
    X=matrix_decomp({p:v.copy() for p,v in D.items()if v});B=[W]
    for v,z in X:
        if residue(v,pivots(B)):B.append(v)
    assert len(B)==len(X)
    C=[{}for _ in B]
    D0=co.defaultdict(dict)
    for i,w in D.items():
        for j,c in w.items():D0[j][i]=c
    for j,w in D0.items():
        a=coordinate_target(B,w);assert a is not None
        for i,v in a.items():C[i][j]=v
    Y=[]
    for a,b in zip(B,C):
        F=[None]*3;F[h]=k;F[target]=a;F[r]=b;Y.append(F)
    assert all(all(v for v in U)for U in Y)
    return Y
def group_options(S,labels,akt):
    D=co.defaultdict(list)
    for g in range(3):
        for i,F in enumerate(S):D[g,m.ray(F[g])].append(i)
    R=[]
    for h in range(3):
        Q0=[];delayed=set()
        for (g,W),I0 in D.items():
            if g==h:continue
            I=tuple(I0)
            if I in delayed:continue
            delayed.add(I)
            if len(I)==1 and not (set(labels[I[0]])&akt):
                continue
            V=[S[i][h]for i in I]
            p,_=dependencies(V,m.P)
            if len(p)<len(I)and not any(set(labels[i])-akt for i in I):
                B=pivots(V);V=list(B.values())
            Q0.append((g,I,V))
        R.append(Q0)
    return R
def action(S,L,active,rr):
    G=group_options(S,L,active);D=[]
    # Enumerate just actual target groups outside the active component or of mixed ancestry.
    for h,Q0 in enumerate(G):
        A=[(g,I,V)for g,I,V in Q0 if any(L[i]&active for i in I)]
        B=[]
        for g in range(3):
            if g==h:continue
            C=co.defaultdict(list)
            for i,F in enumerate(S):
                if not L[i]&active:C[m.ray(F[g])].append(i)
            for I in C.values():B.append((g,tuple(I),[S[i][h]for i in I]))
        for g,I,U in A:
            for k,J,V in B:
                if set(I)&set(J):continue
                _,dd=dependencies([*U,*V],m.P)
                if not dd:continue
                _,d0=dependencies([*U,*V])
                for e in d0:
                    W={}
                    for i,c in e.items():
                        if i<len(U):m.add(W,U[i],c)
                    if not W:continue
                    p=next(iter(W.values()));W=mul(W,1/p)
                    D.append((h,g,k,I,J,W))
    if not D:return None
    rr.shuffle(D); D.sort(key=lambda z:(len(z[-1]),-len(z[3])-len(z[4])))
    for h,g,k,I,J,W in D:
        try:
            X=attach_group(S,I,g,h,W);Y=attach_group(S,J,k,h,W)
        except AssertionError:continue
        X[0],Y[0]=flip(X[0],Y[0],h,rr.choice([Q(-1),Q(1),Q(2)]))
        u=frozenset().union(*(L[i]for i in (*I,*J)))
        Q0=[i for i in range(len(S))if i not in set(I+J)]
        return [*(S[i]for i in Q0),*X,*Y],[*(L[i]for i in Q0),*([u]*(len(X)+len(Y)))],active|set(u),[h,sorted(u),[(j,str(v))for j,v in W.items()]]
    return None

def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);O=[next(j for j,X in enumerate(P)if i in X['I'])for i in range(153)]
 A=json.loads(Path('FMM-A1370-smallest-exact-global-two-plus-envelope-result.json').read_text())['global_envelopes']
 Q0=[];best=153;bestn=4;rr=random.Random(1371);t0=time.monotonic()
 for z in A:
    I=[i for X in z['slots']for i in X]
    assert len(I)==4
    for h in range(3):
        _,ks=dependencies([S[i][h]for i in I])
        for e in ks:
            if len(e)!=4:continue
            for b in range(1,4):
                z0=[0,b];z1=[i for i in range(1,4)if i!=b]
                for gg in [Q(1),Q(-1),Q(2)]:
                    u=plus(S[I[z0[0]]],S[I[z0[1]]],h,e[z0[0]],-e[z0[1]],gg,1)
                    v=plus(S[I[z1[0]]],S[I[z1[1]]],h,-e[z1[0]],e[z1[1]],1,gg)
                    u0,v0=flip(u[0],v[0],h,gg)
                    C=[u0,*u[1:],v0,*v[1:]]
                    K=[i for i in range(153)if i not in I]
                    st=[*(S[i]for i in K),*C];A0=frozenset(O[i]for i in I)
                    ls=[*(frozenset([O[i]])for i in K),*([A0]*6)]
                    Q0.append((I,h,gg,st,ls,A0))
 for x,(I,h,gg,st,ls,ac) in enumerate(Q0):
    if time.monotonic()-t0>120:break
    old=None;path=[]
    for k in range(15):
        R=action(st,ls,ac,rr)
        if R is None:break
        st,ls,ac,o=R;path.append(o)
    if len(ac)>bestn:
        bestn=len(ac);print('new coverage',len(ac),'rank',len(st),'seed',I,flush=True)
        assert m.brent(st)==36**3
        m.dump_tape(f'FMM-A1371-real-exact-coverage-{bestn}.json',st,dict(origin=I,path=path))
    if path:
        S1=shorten(st)
        if len(S1)<best:
            assert m.brent(S1)==36**3;best=len(S1)
            m.dump_tape(f'FMM-A1371-exact-improved-rank-{best}.json',S1,dict(origin=I,path=path))
            print('RANK',best,flush=True)
    if best<153:break
    if x%4==0:print('at',x,'of',len(Q0),'covered',len(ac),'best',bestn,flush=True)
 with Path('FMM-A1371-realized-cascade-summary.json').open('x')as file:json.dump(dict(best=best,coverage=bestn,seeds=len(Q0)),file)
if __name__=='__main__':main()
