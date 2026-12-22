"""Exact lower bounds for rank of a required representative via protected minors."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,functools
import fmm_a1237_portal_native_shears as m
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint
from fmm_a1287_joint_pole_missing_slice_partners import coefficients
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def forms(U,make):
    S=[]
    for i in range(36):S.append({i:Q(1)})
    if make:
        for i,j in it.combinations(range(36),2):
            V={Q(-1),Q(1)}
            for T in U:
                a,b=T.get(i,0),T.get(j,0)
                if a and b:V.add(-a/b)
            for x in sorted(V):S.append({i:Q(1),j:x})
    return S
def signal(F,U):return sum(c*U.get(i,0)for i,c in F.items())
def mask(F,U):return sum(1<<j for j,T in enumerate(U)if signal(F,T))
def search(A,B,T,goal,rich=0):
    X=forms(A,True);Y=forms(B,bool(rich));P=[mask(F,A)for F in X];Q0=[mask(G,B)for G in Y]
    H=[];zero=[];diag=[]
    for j,J in enumerate(Y):
        E=co.defaultdict(Q)
        for k,b in J.items():
            for i in range(36):E[i]+=b*T.get(36*i+k,0)
        z=s=0
        for i,I in enumerate(X):
            if P[i]&Q0[j]:continue
            if signal(I,E):s|=1<<i
            else:z|=1<<i
        H.append(E);zero.append(z);diag.append(s)
    I=set(range(len(Y)))
    # Same pair of zero/nonnull row signatures is interchangeable until choosing that column; selected has no admissible self reuse.
    G={}
    for j,q in enumerate(zip(zero,diag)):
        if q[1]:G.setdefault(q,j)
    V=sorted(G.values(),key=lambda j:(-zero[j].bit_count(),-diag[j].bit_count(),j))
    @functools.lru_cache(maxsize=60000)
    def dfs(mask,depth):
        if not depth:return ()
        for j in V:
            r=diag[j]&mask
            if not r:continue
            s=dfs(mask&zero[j],depth-1)
            if s is not None:return ((r.bit_length()-1,j),*s)
        return None
    K=dfs((1<<len(X))-1,goal)
    count=dfs.cache_info().currsize
    if K:
        U=[X[i]for i,j in K];V=[Y[j]for i,j in K]
        M=[[sum(a*b*T.get(36*i+j,0)for i,a in F.items()for j,b in E.items())for E in V]for F in U]
        assert all(M[i][i] and all(not M[i][j]for j in range(i))for i in range(goal))
        assert all(not(mask(F,A)&mask(E,B))for i,F in enumerate(U)for E in V[:i+1])
        return (U,V,M,count)
    return None
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    J=json.loads(Path('FMM-A1287-joint-pole-missing-slice-partners-result.json').read_text());out=[]
    for G in R:
        if not G['candidates']:continue
        h,g=G['h'],G['g'];U=dirs(S,K,h,g)
        for i in (0,2,4,5,7):
            E=G['candidates'][i];C,X,T,RHS=endpoint(S,U,E)
            _,K0=dependencies(C);drop={max(R)for R in K0}
            I=[j for j in range(len(T))if j not in drop and j not in J[i]['zero_slots']]
            P=pivots(C[j]for j in I);W=list(pivots(residue(X,P)for X in RHS).values())
            A=[T[j][g]for j in I];B=[T[j][h]for j in I]
            target=153-len(I)+1 if i==0 else 152-len(I)+1
            L=[]
            for w in it.product([Q(-1),Q(0),Q(1)],repeat=len(W)):
                if not any(w)or next(v for v in w if v)<0:continue
                V={}
                for c,Z in zip(w,W):
                    if c:m.add(V,Z,c)
                z=search(A,B,V,target,rich=0)
                if z:
                    rows,cols,M,n=z
                    D=dict(coeff=list(map(str,w)),rows=[[[i,str(v)]for i,v in F.items()]for F in rows],
                      cols=[[[i,str(v)]for i,v in F.items()]for F in cols],projection=[list(map(str,R))for R in M],states=n)
                    L.append(D);print('projector',i,target,D,flush=True)
                    break
            print('case',i,'kept',len(I),'width',len(W),'test lower',target,'certificate',bool(L),flush=True)
            out.append(dict(case=i,kept=len(I),width=len(W),test_lower=target,certs=L))
    with Path('FMM-A1289-protected-triangular-joint-pole-result.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
if __name__=='__main__':main()
