"""Simultaneous shared-span lower bound from protected stacked minors."""
from pathlib import Path
from fractions import Fraction as Q
import functools,collections as co,itertools as it,json
import fmm_a1237_portal_native_shears as m
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1289_protected_triangular_joint_pole_lower import forms,mask,signal
def search(A,B,T,n,rich):
    X=forms(A,True);Y=forms(B,rich);P=[mask(F,A)for F in X];Q0=[mask(G,B)for G in Y]
    H=[];Z=[];D=[]
    vals=[c for c in it.product([Q(-1),Q(0),Q(1)],repeat=len(T))if any(c) and next(v for v in c if v)>0]
    for j,J in enumerate(Y):
        E=[co.defaultdict(Q)for _ in T]
        for k,b in J.items():
            for a,U in enumerate(T):
                for i in range(36):E[a][i]+=b*U.get(36*i+k,0)
        valid=[i for i in range(len(X))if not P[i]&Q0[j]]
        R=[[signal(X[i],u)for u in E]for i in valid]
        for v in vals:
            s=z=0
            for i,U in zip(valid,R):
                if sum(a*b for a,b in zip(v,U)):s|=1<<i
                else:z|=1<<i
            if s:Z.append(z);D.append(s);H.append((J,v))
    G={}
    for j,s in enumerate(zip(Z,D)):G.setdefault(s,j)
    V=sorted(G.values(),key=lambda j:(-Z[j].bit_count(),-D[j].bit_count()))
    @functools.lru_cache(maxsize=60000)
    def dfs(M,q):
        if not q:return ()
        for j in V:
            r=M&D[j]
            if r:
                w=dfs(M&Z[j],q-1)
                if w is not None:return ((r.bit_length()-1,j),*w)
    R=dfs((1<<len(X))-1,n)
    if R is None:
        print('no protected minor',len(X),len(Y),len(T),len(V),dfs.cache_info().currsize,flush=True)
        return
    U=[X[i]for i,j in R];V=[H[j]for i,j in R]
    M=[[sum(c*a*b*Z.get(36*i+j,0)for Z,c in zip(T,w)for i,a in F.items()for j,b in E.items())for E,w in V]for F in U]
    assert all(M[i][i] and all(not M[i][j]for j in range(i))for i in range(n))
    assert all(not(mask(F,A)&mask(E,B))for i,F in enumerate(U)for E,w in V[:i+1])
    return dict(rows=[[[i,str(v)]for i,v in F.items()]for F in U],
        cols=[[[[i,str(v)]for i,v in E.items()],list(map(str,w))]for E,w in V],
        projection=[list(map(str,R))for R in M],states=dfs.cache_info().currsize)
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
            target=152-len(I)+1 if i else 154-len(I)+1
            targets=[target]if i not in (2,4) else [target+1]
            for n in targets:
                ok=False
                for tr in (False,True):
                    TP=[{36*(k%36)+k//36:v for k,v in Z.items()}for Z in W]if tr else W
                    s=search(B if tr else A,A if tr else B,TP,n,rich=False)
                    if s:
                        z=dict(case=i,kept=len(I),test_lower=n,transposed=tr,cert=s)
                        print('exact',z,flush=True);out.append(z);ok=True;break
                if not ok:out.append(dict(case=i,kept=len(I),test_lower=n,transposed=None,cert=None))
    with Path('FMM-A1290-protected-stacked-multi-slice-result.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
if __name__=='__main__':main()
