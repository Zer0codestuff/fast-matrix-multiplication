"""Global fixed-ray transfers with a shared left line, independent right repairs."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json,sys
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1296_global_ray_circuit_rankone_transfer import groups,intersect
from fmm_a1297_global_ray_circuit_ranktwo_transfer import matrix,rows
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
def allrays(G):
    L={};high=0
    for A,B in it.combinations(G,2):
        X=intersect(A['u'],B['u'])
        if len(X)>1:high+=1
        for a in X:L[m.ray(a)]=1
    return L,high
def solve_direction(S,G,a,h,tag):
    inside={}
    for i,F in enumerate(G):
        R,V=F['fu'](a)
        if not R:inside[i]=V
    if len(inside)<3:return len(inside),0,0
    base=[];which=[]
    for i,F in enumerate(G):
        for j,V in enumerate(F['v']):
            base.append(outer(F['ray'],V));which.append((i,False,j,V))
    assert len(base)==len(S) and len(dependencies(base,m.P)[0])==len(S)
    for i in inside:
        F=G[i];P0=pivots(F['v'])
        for j in range(36):
            if j in P0:continue
            V={j:Q(1)};base.append(outer(F['ray'],V));which.append((i,True,j,V))
    pp,K=dependencies(base,m.P)
    if not K:return len(inside),0,0
    pv,K=dependencies(base)
    if not K:return len(inside),0,0
    # In a common-left correction, an eligible slot drops exactly when b_i is
    # in its original row space and its native coefficients pair to -1 with a.
    R=[]
    for X in K:
        D={}
        for j,c in X.items():
            i,extra,k,V=which[j]
            if i not in inside:continue
            if extra:D[36*i+k]=c
            else:D[10000+i]=D.get(10000+i,0)+inside[i].get(k,0)*c
        R.append({j:v for j,v in D.items()if v})
    wins=0
    for I in it.combinations(sorted(inside),2):
        C=[{k:v for k,v in X.items()if (k-10000 if k>=10000 else k//36)in I}for X in R]
        target={10000+i:Q(-1)for i in I}
        out=coordinate_target(C,target)
        if out is None:continue
        X={}
        for j,c in out.items():m.add(X,K[j],c)
        up=co.defaultdict(dict)
        for k,c in X.items():
            i,extra,j,V=which[k];m.add(up[i],V,c)
        l,r=(h+1)%3,(h+2)%3;Z=[]
        for i,E in enumerate(G):
            if not up.get(i):Z.extend(S[j]for j in E['i']);continue
            M=matrix(E);m.add(M,outer(a,up[i]),1)
            for A,B in matrix_decomp(rows(M)):
                F=[{}, {}, {}];F[h]=E['ray'];F[l]=A;F[r]=B;Z.append(F)
        assert len(Z)<=len(S)-2
        m.brent(Z);wins+=1
        H=dict(seed=tag,fixed_bank=h,terms=len(Z),target_groups=I,eligible=sorted(inside),
               shared_row=[[i,str(v)]for i,v in a.items()],update={i:[[j,str(v)]for j,v in U.items()]for i,U in up.items()if U})
        m.dump_tape(f'A1236/shared-column-update-{tag}-{h}-{I[0]}-{I[1]}-exact-{len(Z)}.json',Z,H.copy())
        print('exact',H,flush=True)
        if len(Z)<=152:raise SystemExit('verified 152 or below')
    return len(inside),len(K),wins
def main():
    H=[]
    for f in sorted(Path('A1236').glob('full-cleanup-boundary-*-exact-154.json')):
        if sys.argv[1:]and not any(f'-{j}-'in f.stem for j in sys.argv[1:]):continue
        S=load(f)
        for h in range(3):
            G=groups(S,h);L,hi=allrays(G);C=co.Counter()
            for a in L:C[solve_direction(S,G,dict(a),h,f.stem)]+=1
            print(f.stem,h,'lines',len(L),'highdim',hi,'counts',dict(C),flush=True)
            H.append(dict(source=str(f),h=h,lines=len(L),highdim=hi,counts=[[list(k),v]for k,v in sorted(C.items())]))
    with Path('FMM-A1298-shared-column-global-update-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
