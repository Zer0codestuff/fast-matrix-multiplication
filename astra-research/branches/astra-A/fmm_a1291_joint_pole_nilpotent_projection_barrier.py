"""One-surplus pencil obstruction: exact projection data for all joined endpoints."""
from fractions import Fraction as Q
import itertools as it,json
from pathlib import Path
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1279_singular_endpoint_target_deficit import dirs
from fmm_a1282_rankone_for_joint_pole_exit import endpoint
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1287_joint_pole_missing_slice_partners import coefficients
def project(M):
    pairs=((2,3),(14,15),(26,27),(32,33));cols=(30,32,34,35)
    return {(i,j):v for i,(a,b)in enumerate(pairs)for j,k in enumerate(cols)
            if (v:=M.get(36*a+k,0)-M.get(36*b+k,0))}
def main():
    H=json.loads(Path('FMM-A1273-full-jacobian-root-surgery-result.json').read_text())[0]
    S=load(H['source']);K=[{i:Q(v)for i,v in X}for X in H['kernel']]
    R=json.loads(Path('FMM-A1280-joint-singular-endpoint-target-rank-result.json').read_text())
    J=json.loads(Path('FMM-A1287-joint-pole-missing-slice-partners-result.json').read_text());out=[]
    for G in R:
        if not G['candidates']:continue
        h,g=G['h'],G['g'];U=dirs(S,K,h,g)
        for j,E in enumerate(G['candidates']):
            C,X,T,RHS=endpoint(S,U,E)
            _,K0=dependencies(C);drop={max(R)for R in K0}
            I0=[i for i in range(len(T))if i not in drop]
            P=pivots(C[i]for i in I0);W=list(pivots(residue(X,P)for X in RHS).values())
            F=coefficients([C[i]for i in I0]+W,RHS)
            I=[i for i,V in zip(I0,F)if V]
            assert I==[i for i in I0 if i not in J[j]['zero_slots']]
            P=pivots(C[i]for i in I)
            WW=list(pivots(residue(X,P)for X in RHS).values())
            assert W==WW
            P0=list(pivots(project(C[i])for i in I).values())
            assert P0==[{(1,2):Q(1)}]
            PP=list(map(project,W))
            assert PP==[{(i,i):Q(-1)for i in range(4)}]+[{}for i in range(len(W)-1)]
            B=coefficients([C[i]for i in I]+W,RHS)[len(I):]
            assert len(pivots(B))==len(W)
            lower=4+len(W)-1
            L=dict(case=j,kept=len(I),missing=len(W),residual_lower=lower,total_lower=lower+len(I),
                physical_rows=[[2,3],[14,15],[26,27],[32,33]],physical_cols=[30,32,34,35],
                projected_existing='span of E[1,2]',projected_missing=['-I4']+['0']*(len(W)-1))
            out.append(L);print(L,flush=True)
    with Path('FMM-A1291-joint-pole-nilpotent-projection-result.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
if __name__=='__main__':main()
