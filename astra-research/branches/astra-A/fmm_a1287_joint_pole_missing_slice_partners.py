"""Find exchangeable retained columns around the rank-two missing endpoint slice."""
from fractions import Fraction as Q
import itertools as it,collections as co,json
from pathlib import Path
import fmm_a1237_portal_native_shears as m
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint
from fmm_a1281_static_pair_carrier_cuts import cut_vectors
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1280_joint_singular_endpoint_target_rank import coordinates
def coefficients(D,Y):
    V={}
    def decomp(X):
        R=X.copy();C={}
        for i,(p,L)in V.items():
            a=R.get(i,0)
            if a:m.add(R,p,-a);m.add(C,L,a)
        return R,C
    for i,Z in enumerate(D):
        R,C=decomp(Z)
        if R:
            U={i:Q(1)};m.add(U,C,-1)
            k=min(R);a=R[k];V[k]=({j:v/a for j,v in R.items()},{j:v/a for j,v in U.items()})
    O=[{}for _ in D]
    for j,X in enumerate(Y):
        R,C=decomp(X);assert not R
        for i,w in C.items():O[i][j]=w
    return O
def test(S,U,E):
    C,X,T,Y=endpoint(S,U,E)
    pp,K=dependencies(C)
    drop={max(Z)for Z in K};J=[i for i in range(len(C))if i not in drop]
    P=pivots(C);R0=list(pivots(residue(X,P)for X in Y).values())
    D=[C[i]for i in J]+R0
    B=coefficients(D,Y)
    h,g=E['axis'],E['varied'];u=3-h-g
    M=B[len(J):];G=co.defaultdict(list);partner=[];dead=[]
    MP=pivots(M)
    for j,F in enumerate(B[:len(J)]):
        if not F:dead.append(J[j])
        else:
            D0=residue(F,MP)
            if not D0:partner.append(J[j])
            else:G[m.ray(D0)].append((J[j],F))
    W=[]
    for X in R0:
        X0=co.defaultdict(dict)
        for a,c in X.items():X0[a//36][a%36]=c
        W.append(len(dependencies(X0.values())[0]))
    xR=[[[k,str(v)]for k,v in sorted(V.items())]for V in M]
    count=co.Counter(len(L)for L in G.values())
    R=dict(pole_length=len(J),missing_slices=xR,rank_of_representatives=W,all_in_missing_span_partners=partner,zero_slots=dead,
        projected_plane_groups=[[(i,[[j,str(c)]for j,c in sorted(V.items())])for i,V in L]for L in G.values()if len(L)>=3],
        group_histogram=dict(count))
    return R
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    out=[]
    for G in R:
        if not G['candidates']:continue
        h,g=G['h'],G['g'];U=dirs(S,K,h,g)
        for i,E in enumerate(G['candidates']):
            if E['exact_saved']<1:continue
            R0=test(S,U,E);out.append(R0)
            print(i, {k:v for k,v in R0.items()if k!='projected_plane_groups'},flush=True)
    with Path('FMM-A1287-joint-pole-missing-slice-partners-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
