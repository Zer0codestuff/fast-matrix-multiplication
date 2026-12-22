"""Common two-plane updates with safe rank factorization and two exact local deletions."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1296_global_ray_circuit_rankone_transfer import groups
from fmm_a1297_global_ray_circuit_ranktwo_transfer import matrix,rows
from fmm_a1298_shared_column_global_update import allrays
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
def fitmod(C,f):
    R=dependencies(C+[f],m.P)[1]
    return next((X for X in R if X.get(len(C))),None)
def plane_key(A):
    B=pivots(A);P=list(B)
    for i,k in enumerate(P[::-1]):
        for j in P[:len(P)-1-i]:
            c=B[j].get(k,0)
            if c:m.add(B[j],B[k],-c)
    return tuple(tuple(sorted(B[k].items()))for k in sorted(B))
def planes(G):
    D={}
    for F in G:
        for A,B in it.combinations(F['u'],2):
            D[plane_key([A,B])]=1
    V=list(allrays(G)[0])
    for A,B in it.combinations(V,2):
        D[plane_key([dict(A),dict(B)])]=1
    return list(D)
def local_data(G,L):
    X=[]
    for i,F in enumerate(G):
        U=F['u'];V=F['v'];r=len(U)
        if not (set().union(*(W.keys()for W in U))&set().union(*(W.keys()for W in L))):Z=[]
        else:
            p0,Z=dependencies([*U,*L],m.P)
            if Z:p0,Z=dependencies([*U,*L])
        inside=[]
        for W in Z:
            j={i:v for i,v in W.items()if i<r};k={i-r:-v for i,v in W.items()if i>=r}
            assert j and k;inside.append((j,k))
        X.append(inside)
    return X
def buildvars(G,L,X):
    A=[];meta=[]
    for i,F in enumerate(G):
        U,V=F['u'],F['v'];r=len(U)
        R0=pivots(v for u,v in X[i])
        outside=[]
        for j in range(2):
            v={j:Q(1)};t=residue(v,R0)
            if t:
                outside.append(v);p=min(t);c=t[p];R0[p]={k:v/c for k,v in t.items()}
        for u,w in X[i]:
            for j in range(36):meta.append((i,w,{j:Q(1)},u))
        pp,K=dependencies([{j:a.get(k,0)for j,(a,b)in enumerate(X[i])if a.get(k,0)}for k in range(r)])
        for w in outside:
            for z in K:
                B={}
                for j,v in z.items():m.add(B,V[j],v)
                meta.append((i,w,B,None))
    for i,w,B,u in meta:
        V=outer(G[i]['ray'],B);A.append({1296*j+k:c*v for j,v in w.items()for k,c in V.items()})
    return A,meta
def score(G,X,K,Z):
    C=[]
    for k,W in enumerate(K):
        T={}
        for i,v in W.items():
            group,w,B,u=Z[i]
            if u is None:continue
            for j,c in u.items():m.add(T,{(group,j,k):b for k,b in B.items()},v*c)
        C.append(T)
    return C
def main():
    H=[]
    for f in sorted(Path('A1236').glob('full-cleanup-boundary-*-exact-154.json')):
        if sys.argv[1:]and not any(f'-{j}-'in f.stem for j in sys.argv[1:]):continue
        S=load(f)
        for h in range(3):
            G=groups(S,h);P=planes(G);C=co.Counter();wins=[]
            for j,key in enumerate(P):
                L=list(map(dict,key));X=local_data(G,L)
                prospective=[(i,k)for i,Z in enumerate(X)for k in range(len(G[i]['u']))if any(k in a for a,b in Z)]
                if len(prospective)<2 or sum(bool(a)for a in X)<2:continue
                C['tested']+=1
                A,Z=buildvars(G,L,X);pp,K=dependencies(A,m.P)
                if not K:continue
                C['nonzero_kernel']+=1
                V=score(G,X,K,Z)
                for I in it.combinations(prospective,2):
                    T={(*i,k):-c for i in I for k,c in G[i[0]]['v'][i[1]].items()}
                    W=[{k:Q(v)for k,v in X0.items()if k[:2] in I}for X0 in V]
                    if not fitmod(W,T):continue
                    pe,Ke=dependencies(A);Ve=score(G,X,Ke,Z)
                    We=[{k:v for k,v in X0.items()if k[:2] in I}for X0 in Ve]
                    u=coordinate_target(We,T)
                    C['linear_candidate_lifted' if u is not None else 'mod_only']+=1
                    if u is None:continue
                    R={}
                    for i,c in u.items():m.add(R,Ke[i],c)
                    update=co.defaultdict(dict)
                    for i,c in R.items():
                        g,w,B,e=Z[i]
                        A0={}
                        for q,v in w.items():m.add(A0,L[q],v)
                        m.add(update[g],outer(A0,B),c)
                    Z0=[]
                    for i,E in enumerate(G):
                        if not update.get(i):Z0.extend(S[j]for j in E['i']);continue
                        M=matrix(E);m.add(M,update[i],1)
                        for A0,B0 in matrix_decomp(rows(M)):
                            F=[{}, {}, {}];F[h]=E['ray'];F[(h+1)%3]=A0;F[(h+2)%3]=B0;Z0.append(F)
                    assert len(Z0)<=len(S)-2
                    m.brent(Z0)
                    d=dict(source=str(f),bank=h,plane=j,target=I,rank=len(Z0))
                    wins.append(d);print('exact',d,flush=True)
                    m.dump_tape(f'A1236/common-two-plane-{f.stem}-{h}-{j}-exact-{len(Z0)}.json',Z0,d.copy())
                    if len(Z0)<=152:raise SystemExit('verified 152 or below')
            print(f.stem,h,'planes',len(P),'counts',dict(C),flush=True)
            H.append(dict(source=str(f),bank=h,planes=len(P),counts=dict(C),wins=wins))
    with Path('FMM-A1299-two-plane-global-transfer-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
