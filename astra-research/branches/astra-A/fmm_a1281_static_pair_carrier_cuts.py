"""Exact fixed-dyad-span carrier spaces on pole seed; codimension two shell."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1280_joint_singular_endpoint_target_rank import coordinates
def carriers(S,h,g):
    Q0=coordinates(S,g,h)
    G=co.defaultdict(list)
    for i,F in enumerate(S):G[m.ray(F[h])].append(i)
    R=[]
    for a,I in G.items():
        C=dict(a)
        D=[Q0(outer({k:Q(1)},C))for k in range(36)]
        X=[A for A,B in D]
        p0,K=dependencies(X,m.P)
        assert len(K)>=len(I)
        if len(K)==len(I):
            # exact native span attains upper bound from modular residue rank
            U=[{j:v*S[i][h][min(C)]for j,v in S[i][g].items()}for i in I]
            Z=[{i:Q(1)}for i in I]
        else:
            p0,U=dependencies(X)
            Z=[]
            for w in U:
                V={}
                for j,u in w.items():m.add(V,D[j][1],u)
                Z.append(V)
        assert len(Z)==len(U) and len(Z)>=len(I)
        R.append(dict(indices=I,ray=C,left=U,span=Z,native=len(I)==len(Z)))
    return R
def lprod(a,b):
    if len(a)>len(b):a,b=b,a
    return sum(v*b.get(j,0)for j,v in a.items())
def restrict(D,X,cut):
    if not cut:return list(zip(D,X))
    vals=[lprod(V,cut[0])for V in D]
    k=next((k for k,q in enumerate(vals)if q),None)
    if k is None:return restrict(D,X,cut[1:])
    M=[];N=[]
    for i,q in enumerate(vals):
        if i==k:continue
        L,R=D[i].copy(),X[i].copy()
        if q:
            m.add(L,D[k],-q/vals[k]);m.add(R,X[k],-q/vals[k])
        M.append(L);N.append(R)
    return restrict(M,N,cut[1:])
def cut_vectors(S,b,limit=350):
    D=[F[b]for F in S];G=co.defaultdict(list)
    for i,F in enumerate(D):G[m.ray(F)].append(i)
    P=[]
    for l,R in G.items():
        K=min(D[R[0]])
        for i,j in it.combinations(R,2):
            P.append({i:Q(1),j:-D[i][K]/D[j][K]})
    for i,j,k in it.combinations((v[0]for v in G.values()),3):
        if not (D[i].keys()|D[j].keys())>=D[k].keys():continue
        p0,U=dependencies([D[i],D[j],D[k]],m.P)
        if not U:continue
        p0,U=dependencies([D[i],D[j],D[k]])
        for Z in U:
            assert len(Z)==3
            P.append({[i,j,k][u]:v for u,v in Z.items()})
            if len(P)>=limit:return P
    return P
def assess(S,R,cut,mod=None):
    if mod:
        from fmm_a1276_nonlinear_pole_free_second_order_pilot import rankadd,modpoly
    D=[]
    for E in R:
        U=restrict(E['span'],E['left'],cut)
        for A,B in U:D.append((A,B,E['ray']))
    p0,K=dependencies([A for A,B,C in D],mod)
    return len(p0),D,K
def main():
    S=load('A1236/selected-two-pole-154-exact-seed.json');m.brent(S)
    H=[]
    for h in range(3):
        g=(h+1)%3;b=(h+2)%3
        R=carriers(S,h,g);P=cut_vectors(S,b,limit=175);C=co.Counter()
        print(h,'extra',[(x['indices'],len(x['span']))for x in R if not x['native']],'cuts',len(P),flush=True)
        for i,A in enumerate(P):
            k,W,K=assess(S,R,[A],m.P);C[1,k]+=1
            if k==153:print('codim1 candidate',h,i,A,flush=True)
        for i,j in it.combinations(range(len(P)),2):
            # distinct projective circuits use distinct supports
            k,W,K=assess(S,R,[P[i],P[j]],m.P);C[2,k]+=1
            if k==152:print('codim2 candidate',h,i,j,P[i],P[j],flush=True)
        print(h,dict(C),flush=True)
        H.append(dict(h=h,g=g,extra=[[E['indices'],len(E['span'])]for E in R if not E['native']],cut_counts=[[list(k),v]for k,v in sorted(C.items())]))
    with Path('FMM-A1281-static-pair-carrier-cuts-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
