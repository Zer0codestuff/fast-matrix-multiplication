"""One common matrix update transported through a GLOBAL fixed-ray dependency."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def decomp(V):
    B={}
    def fit(X):
        R=X.copy();C={}
        for i,(V,L)in B.items():
            a=R.get(i,0)
            if a:m.add(R,V,-a);m.add(C,L,a)
        return R,C
    for j,U in enumerate(V):
        X,C=fit(U)
        assert X
        R={j:Q(1)};m.add(R,C,-1)
        k=min(X);a=X[k];B[k]=({i:v/a for i,v in X.items()},{i:v/a for i,v in R.items()})
    return fit
def intersect(A,B):
    if not (set().union(*(X.keys()for X in A))&set().union(*(X.keys()for X in B))):return []
    if len(A)==len(B)==1:
        return A if m.ray(A[0])==m.ray(B[0])else []
    _,K=dependencies(A+B,m.P)
    if not K:return []
    _,L=dependencies(A+B)
    R=[]
    for X in L:
        Z={}
        for i,v in X.items():
            if i<len(A):m.add(Z,A[i],v)
        assert Z
        R.append(Z)
    return R
def groups(S,h):
    a,b=(h+1)%3,(h+2)%3
    G=co.defaultdict(list)
    for i,F in enumerate(S):G[m.ray(F[h])].append(i)
    R=[]
    for C,I in G.items():
        C=dict(C);k=min(C)
        X=[S[i][a]for i in I];Y=[{j:v*S[i][h][k]for j,v in S[i][b].items()}for i in I]
        R.append(dict(ray=C,i=I,u=X,v=Y,fu=decomp(X),fv=decomp(Y)))
    return R
def candidate(A,B,a,b,wanted,available):
    target={}
    for i in wanted:m.add(target,A[i]['ray'],-B[i])
    S=[i for i in available if i not in wanted]
    D0=coordinate_target([A[i]['ray']for i in S],target)
    if D0 is None:return
    return {**{S[i]:c for i,c in D0.items()},**{i:B[i]for i in wanted}}
def materialize(S,G,w,a,b,h):
    R=[];l,r=(h+1)%3,(h+2)%3
    for j,E in enumerate(G):
        if j not in w:
            R.extend(S[i]for i in E['i']);continue
        X=co.defaultdict(dict)
        for A,B in zip(E['u'],E['v']):
            for i,c in A.items():m.add(X[i],B,c)
        for i,c in a.items():m.add(X[i],b,w[j]*c)
        for U,V in matrix_decomp({i:V for i,V in X.items()if V}):
            T=[{}, {}, {}];T[h]=E['ray'];T[l]=U;T[r]=V;R.append(T)
    m.brent(R)
    return R
def try_seed(S,h,tag):
    G=groups(S,h);K={}
    counts=co.Counter();result=[]
    for i,j in it.combinations(range(len(G)),2):
        U=intersect(G[i]['u'],G[j]['u'])
        if not U:continue
        V=intersect(G[i]['v'],G[j]['v'])
        if not V:continue
        counts['double_intersection_pairs']+=1
        counts['highdim_pairs']+=len(U)>1 or len(V)>1
        for A,B in it.product(U,V):
            k=(m.ray(A),m.ray(B));K[k]=True
    for a0,b0 in K:
        a,b=dict(a0),dict(b0);safe=[];D={}
        for i,F in enumerate(G):
            r,u=F['fu'](a);s,v=F['fv'](b)
            if not r or not s:safe.append(i)
            if not r and not s:
                phi=sum(c*v.get(j,0)for j,c in u.items())
                if phi:D[i]=-1/phi
        if len(D)<2:continue
        counts[f'eligible_{len(D)}']+=1
        for n in range(2,min(6,len(D))+1):
            for I in it.combinations(D,n):
                c=candidate(G,D,a,b,I,safe)
                counts['tested']+=1
                if not c and n>=3:
                    for q in set(range(len(G)))-set(safe):
                        c=candidate(G,D,a,b,I,[*safe,q]);counts['paid_tested']+=1
                        if c:break
                if c:
                    R=materialize(S,G,c,a,b,h)
                    assert len(R)<=len(S)-2
                    take=dict(source=tag,fixed_bank=h,terms=len(R),dropped_group_ids=I,
                              update=[[i,str(v)]for i,v in c.items()],left=[[i,str(v)]for i,v in a.items()],right=[[i,str(v)]for i,v in b.items()])
                    m.dump_tape(f'A1236/common-rankone-transfer-{tag}-{h}-exact-{len(R)}-{len(result)}.json',R,take.copy())
                    result.append(take);print('EXACT RANK REDUCTION',take,flush=True)
                    if len(R)<=152:raise SystemExit('verified 152 or below')
    print(tag,h,'candidates',len(K),dict(counts),flush=True)
    return dict(tag=tag,h=h,candidates=len(K),counts=counts,formulas=result)
def main():
    H=[]
    for f in sorted(Path('A1236').glob('full-cleanup-boundary-*-exact-154.json')):
        S=load(f)
        for h in range(3):H.append(try_seed(S,h,f.stem))
    for h in range(3):H.append(try_seed(m.evaluation(m.A['base']),h,'portal153'))
    with Path('FMM-A1296-global-ray-circuit-rankone-transfer-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
